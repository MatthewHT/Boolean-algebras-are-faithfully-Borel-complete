import StrictPresentation

namespace StrictPresentation.Charts

/-- A change of labels on a fixed finite vertex set. -/
structure Relabel {n : Nat} (G H : Graph n) where
  hom : Emb G H
  inv : Emb H G
  left : ∀ x, inv.map (hom.map x) = x
  right : ∀ x, hom.map (inv.map x) = x

private def idEmb {n} (G : Graph n) : Emb G G :=
  ⟨id, fun _ _ h => h, fun _ _ => Iff.rfl⟩

def Relabel.refl {n} (G : Graph n) : Relabel G G :=
  ⟨idEmb G, idEmb G, fun _ => rfl, fun _ => rfl⟩

def Relabel.symm {n} {G H : Graph n} (e : Relabel G H) : Relabel H G :=
  ⟨e.inv, e.hom, e.right, e.left⟩

def Relabel.trans {n} {G H K : Graph n} (e : Relabel G H) (d : Relabel H K) :
    Relabel G K :=
  ⟨e.hom.thenEmb d.hom, d.inv.thenEmb e.inv,
    fun x => (congrArg e.inv.map (d.left _)).trans (e.left x),
    fun x => (congrArg d.hom.map (e.right _)).trans (d.right x)⟩

private def classOf {n} (G : Graph n) :
    {p : Graph n → Prop // ∃ H, p H} :=
  ⟨fun H => Nonempty (Relabel G H), G, ⟨Relabel.refl G⟩⟩

private noncomputable def pick {n} (p : {p : Graph n → Prop // ∃ H, p H}) : Graph n :=
  Classical.choose p.property

/-- A representative depends only on the isomorphism class of the finite graph. -/
noncomputable def rep {n} (G : Graph n) : Graph n := pick (classOf G)

noncomputable def chart {n} (G : Graph n) : Relabel G (rep G) :=
  Classical.choice (Classical.choose_spec (classOf G).property)

private def castEmb {n} {G H : Graph n} (e : G = H) : Emb G H := e ▸ idEmb G

private theorem cast_map {n} {G H : Graph n} (e : G = H) (x : Fin n) :
    (castEmb e).map x = x := by cases e; rfl

theorem rep_eq_iff {n} {G H : Graph n} : rep G = rep H ↔ Nonempty (Relabel G H) := by
  constructor
  · intro h
    have same : Relabel (rep G) (rep H) := h ▸ Relabel.refl (rep G)
    exact ⟨((chart G).trans same).trans (chart H).symm⟩
  · rintro ⟨e⟩
    apply congrArg pick
    apply Subtype.ext
    funext K
    exact propext ⟨fun ⟨u⟩ => ⟨e.symm.trans u⟩, fun ⟨v⟩ => ⟨e.trans v⟩⟩

private theorem ext {m n} {G : Graph m} {H : Graph n} {u v : Emb G H}
    (h : ∀ x, u.map x = v.map x) : u = v := by
  cases u; cases v
  cases funext h
  rfl

noncomputable def transport {m n} {G : Graph m} {H : Graph n} (f : Emb G H) :
    Emb (rep G) (rep H) := ((chart G).inv.thenEmb f).thenEmb (chart H).hom

theorem transport_comp {a b c} {F : Graph a} {G : Graph b} {H : Graph c}
    (f : Emb F G) (g : Emb G H) :
    (transport f).thenEmb (transport g) = transport (f.thenEmb g) := by
  apply ext
  intro x
  simp only [transport, Emb.thenEmb, Relabel.left]

/-- Canonicalization retains the vertex map, including automorphism data. -/
theorem transport_injective {m n} {G : Graph m} {H : Graph n} {f g : Emb G H}
    (eq : transport f = transport g) : f = g := by
  apply ext
  intro x
  have h := congrArg (fun z : Emb (rep G) (rep H) => z.map ((chart G).hom.map x)) eq
  exact (chart H).hom.injective _ _ (by simpa only [transport, Emb.thenEmb, Relabel.left] using h)

noncomputable def tag {a b} {G : Graph a} {H : Graph b} (f : Emb G H) (h : a < b) :
    Presented := label (.ofEmb (transport f) h)

theorem tag_comp {a b c} {F : Graph a} {G : Graph b} {H : Graph c}
    (f : Emb F G) (g : Emb G H) (hf : a < b) (hg : b < c) :
    tag f hf + tag g hg = tag (f.thenEmb g) (Nat.lt_trans hf hg) := by
  unfold tag
  rw [label_compose, transport_comp]

/-- Chosen isomorphism through the common representative of the middle graphs. -/
noncomputable def align {n} {G H : Graph n} (e : Nonempty (Relabel G H)) : Emb G H :=
  ((chart G).hom.thenEmb (castEmb (rep_eq_iff.mpr e))).thenEmb (chart H).inv

private theorem compose_cast {a b c} {F : Graph a} {U V : Graph b} {T : Graph c}
    (f : Emb F U) (g : Emb V T) (h : U = V) (hf : a < b) (hg : b < c) :
    label (.ofEmb f hf) + label (.ofEmb g hg) =
    label (.ofEmb ((f.thenEmb (castEmb h)).thenEmb g) (Nat.lt_trans hf hg)) := by
  cases h
  exact label_compose f g hf hg

theorem tag_comp_iso {a b c} {F : Graph a} {U V : Graph b} {T : Graph c}
    (f : Emb F U) (g : Emb V T) (e : Nonempty (Relabel U V)) (hf : a < b) (hg : b < c) :
    tag f hf + tag g hg = tag ((f.thenEmb (align e)).thenEmb g) (Nat.lt_trans hf hg) := by
  unfold tag
  rw [compose_cast _ _ (rep_eq_iff.mpr e)]
  have h : ((transport f).thenEmb (castEmb (rep_eq_iff.mpr e))).thenEmb (transport g) =
      transport ((f.thenEmb (align e)).thenEmb g) := by
    apply ext
    intro x
    rfl
  rw [h]

theorem tag_mismatch {a b c} {F : Graph a} {U V : Graph b} {T : Graph c}
    (f : Emb F U) (g : Emb V T) (hne : ¬ Nonempty (Relabel U V)) (hf : a < b) (hg : b < c) :
    tag f hf + tag g hg = error (c-a) (by omega) :=
  label_mismatch _ _ _ _ (fun h => hne (rep_eq_iff.mp h))

end StrictPresentation.Charts
