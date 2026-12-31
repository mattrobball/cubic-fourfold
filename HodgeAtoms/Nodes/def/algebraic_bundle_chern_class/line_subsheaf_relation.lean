module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.subline_frames
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.line_frames_relation
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite TauCeti.AlgebraicGeometry
open scoped BigOperators Classical

namespace HodgeAtoms

/-- **Grothendieck's relation for a line subsheaf of a pulled-back bundle.** Let `f : Y ⟶ Z`,
let `E` be locally free of rank `r` on `Z` and `ι : L ⟶ f^* E` a line subbundle. Then
`∑ f^* cᵢ(E) ∪ c₁(L)^(r-i) = 0` in the cohomology of `Y(ℂ)`. -/
@[blueprint "algebraic_bundle_chern_class_line_subsheaf_relation"]
theorem algebraicBundleChernClass_relation_of_line_subsheaf
    (Y Z : Over (Spec ↧ℂ)) (f : Y ⟶ Z) (r : ℕ)
    (E : FiniteLocallyFreeSheaf.FixedRank Z.left r)
    (L : InvertibleSheaf Y.left)
    (ι : L.obj ⟶ (Scheme.Modules.pullback f.left).obj E.obj.obj)
    (hι : ∀ x : ComplexPoint Y, Mono ((Scheme.Modules.pullback x.left).map ι)) :
    ∑ i : Fin (Module.finrank ℂ (Fin r → ℂ) + 1),
      ordinaryCohomologyPullback ℂ (Point.continuousMap f)
          (algebraicBundleChernClass Z r E ℂ i) *
        (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
          (algebraicLineBundleComplexFirstChern Y L)) ^
          (Module.finrank ℂ (Fin r → ℂ) - i.1) = 0 := by
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas Z r E
  let Λ := topologicalLineBundleOnPoints Y L.obj t
  let V := topologicalVectorBundleOnPoints Z r E a
  let g : C(ComplexPoint Y, ComplexPoint Z) := Point.continuousMap f
  obtain ⟨v, hvc, hv0, hcomp⟩ := qrrFlowSublineFrames Y Z f r E L ι hι a
  have hrel := masterNormalChernClass_relation_of_line_frames (ComplexPoint Z) (ComplexPoint Y)
    (Fin r → ℂ) Λ V g v hvc hv0 hcomp ℂ
  have hmap : ∀ c : OrdinaryCohomologyRing (ComplexPoint Z) ℂ,
      ordinaryCohomologyPullback ℂ g c =
        (DirectSum.map fun n =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom g) n).hom.toAddMonoidHom) c := by
    intro c
    refine DFinsupp.ext fun n => ?_
    rw [DirectSum.map_apply]
    exact HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ (TopCat.ofHom g) c n
  have hL : algebraicLineBundleComplexFirstChern Y L =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom ℂ)
          (TopCat.of (ComplexPoint Y))).1.2 2).hom
          (TauCeti.lineFirstChernClass ℂ Λ.Fiber (Module.finrank_self ℂ)))) := by
    refine (algebraicLineBundleComplexFirstChern_eq Y L).trans ?_
    exact singularCohomologyULiftEquiv_apply ℂ _ 2 _
  rw [algebraicBundleChernClass_eq Z r E a ℂ, hL]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hrel
  rw [hmap]

end HodgeAtoms
