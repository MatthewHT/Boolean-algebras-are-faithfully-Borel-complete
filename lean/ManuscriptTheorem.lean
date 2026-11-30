import KetonenInterface
import StrictMain
import ScottConstruction

namespace FaithfulBorel

/-- Sections 3 and 4 give a faithful reduction from countable graphs to
    countable Boolean algebras for every rigid realization of the strict
    finite-embedding monoid. -/
theorem faithfulGraphReduction (R : RealizationTable.RigidRealization) :
    IsFaithfulReduction graphSpace baSpace GraphEq BAEq
      (OnePoint.graphSum (RealizationTable.table R) (RealizationTable.laws R)) :=
  graph_reduction_of_rigid_realization R ScottConstruction.scott_principle

/-- The hypothesis named rigidKetonen is the part of the manuscript's
    Theorem 2.1 used here. Its inputs for the concrete finite-embedding
    monoid, including countability and conicality, are all proved above. -/
theorem booleanAlgebras_faithfullyBorelComplete
    (rigidKetonen : KetonenInterface.RigidKetonen)
    (graphs : FaithfullyBorelComplete graphSpace GraphEq)
    (separation : ProjectionSeparation) : FaithfullyBorelComplete baSpace BAEq :=
  booleanAlgebras_faithfullyBorelComplete_of_rigidKetonen
    (KetonenInterface.onStrict rigidKetonen) ScottConstruction.scott_principle graphs separation

end FaithfulBorel
