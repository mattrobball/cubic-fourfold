module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.prestable_map_gluing
import all HodgeAtoms.Nodes.«def».curve_gluing.prestable_map_gluing
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_pushout
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_markings.api
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.binary_prestable

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Genus zero and the evaluations on the first curve after binary clutching. -/
@[blueprint "HodgeAtoms.seidelClutchMap"]
theorem seidelClutchMap {S V : Scheme.{0}} {q : V ⟶ S} {m n : ℕ}
    (F : PrestableMap q (m+1)) (G : PrestableMap q (n+1))
    (hp : Stack.GenusZero F.curve.toBase) (hq : Stack.GenusZero G.curve.toBase)
    (h : F.ev (Fin.last m) = G.ev (Fin.last n)) :
    Stack.GenusZero (prestableMapGluing F G h).curve.toBase ∧
      ∀ i : Fin m, (prestableMapGluing F G h).ev (Fin.castAdd n i) = F.ev i.castSucc := by
  let P := F.curve
  let Q := G.curve
  have := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  constructor
  · exact (Stack.trr_binary_prestable P.toBase Q.toBase hp hq _ _
      (P.marking_comp_toBase _) (Q.marking_comp_toBase _)
      (P.range_marking_subset_smoothLocus _) (Q.range_marking_subset_smoothLocus _)
      _ _ (sectionGluingFamily P Q).toBase
      (by simp [sectionGluingFamily, sectionGluingOver])
      (by simp [sectionGluingFamily, sectionGluingOver])
      (sectionGluing_pushout P Q).1).2.1
  · intro i
    rw [← PrestableMap.marking_comp_map, ← PrestableMap.marking_comp_map]
    change sectionGluingMarkings P Q (Fin.castAdd n i) ≫
      (prestableMapGluing F G h).map = _
    have he : P.marking (Fin.last m) ≫ F.map = Q.marking (Fin.last n) ≫ G.map := by
      exact (F.marking_comp_map _).trans (h.trans (G.marking_comp_map _).symm)
    rw [sectionGluingMarkings_castAdd]
    exact (Category.assoc (P.marking i.castSucc)
      (pushout.inl (P.marking (Fin.last m)) (Q.marking (Fin.last n)))
      (pushout.desc F.map G.map he)).trans
        (congrArg (P.marking i.castSucc ≫ ·) (pushout.inl_desc F.map G.map he))

end HodgeAtoms
