module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.dual_finite_locally_free.restriction_internal_hom_isomorphism
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.compatible_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.presheaf_determinant_pairing_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.determinant_dual_pairing_sheafification

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- The exterior-product determinant map for a short exact sequence is characterized on a cover
by exact-compatible local frames: the middle frame begins with the image of the submodule frame,
and its remaining vectors lift the quotient frame. Under the local wedge trivializations supplied
by `determinant_line_bundle_invertible`, the map sends the middle wedge to the tensor of the two
outer wedges. The cover is local; no global splitting is assumed. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.multiplicative_iso"]
theorem determinant_multiplicative_iso
    (S : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral S.left] [IsProjective S.hom]
    [SmoothOfRelativeDimension 2 S.hom]
    (r r' r'' : ℕ) (E' E E'' : S.left.Modules)
    (f : E' ⟶ E) (g : E ⟶ E'') (hfg : f ≫ g = 0)
    (hr : r = r' + r'')
    (hseq : ShortComplex.ShortExact (ShortComplex.mk f g hfg))
    (hE' : ∃ (I : Type) (U : I → S.left.Opens),
      (Opens.grothendieckTopology S.left).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r')) ≅
          E'.over (U i)))
    (hE : ∃ (I : Type) (U : I → S.left.Opens),
      (Opens.grothendieckTopology S.left).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r)) ≅
          E.over (U i)))
    (hE'' : ∃ (I : Type) (U : I → S.left.Opens),
      (Opens.grothendieckTopology S.left).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r'')) ≅
          E''.over (U i))) :
    let D := (SheafOfModules.exteriorPower S.left.sheaf r).obj E
    let D' := (SheafOfModules.exteriorPower S.left.sheaf r').obj E'
    let D'' := (SheafOfModules.exteriorPower S.left.sheaf r'').obj E''
    ∃ φ : D ≅ D' ⊗ D'',
      ∃ (I : Type) (U : I → S.left.Opens),
        (Opens.grothendieckTopology S.left).CoversTop U ∧
        ∃ (e' : ∀ i, SheafOfModules.free
              (R := S.left.ringCatSheaf.over (U i)) (ULift (Fin r')) ≅ E'.over (U i))
          (e : ∀ i, SheafOfModules.free
              (R := S.left.ringCatSheaf.over (U i)) (ULift (Fin r)) ≅ E.over (U i))
          (e'' : ∀ i, SheafOfModules.free
              (R := S.left.ringCatSheaf.over (U i)) (ULift (Fin r'')) ≅ E''.over (U i)),
          (∀ i,
            letI : MonoidalCategory
                (SheafOfModules (S.left.ringCatSheaf.over (U i))) :=
              TauCeti.SheafOfModules.monoidalCategory (S.left.sheaf.over (U i))
            let fU := (SheafOfModules.overFunctor S.left.ringCatSheaf (U i)).map f
            let gU := (SheafOfModules.overFunctor S.left.ringCatSheaf (U i)).map g
            (∀ k : Fin r',
              SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i)) (ULift.up k) ≫
                  (e' i).hom ≫ fU =
                SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i))
                    (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ (e i).hom) ∧
              (∀ k : Fin r',
                SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i))
                    (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫
                    (e i).hom ≫ gU = 0) ∧
              (∀ k : Fin r'',
                SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i))
                    (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫
                    (e i).hom ≫ gU =
                  SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i)) (ULift.up k) ≫
                    (e'' i).hom)) ∧
          ∀ i,
            letI : MonoidalCategory
                (SheafOfModules (S.left.ringCatSheaf.over (U i))) :=
              TauCeti.SheafOfModules.monoidalCategory (S.left.sheaf.over (U i))
            let hE := (HodgeAtoms.determinant_line_bundle_invertible S.left r E).1
              (U i) (e i)
            let hE' := (HodgeAtoms.determinant_line_bundle_invertible S.left r' E').1
              (U i) (e' i)
            let hE'' := (HodgeAtoms.determinant_line_bundle_invertible S.left r'' E'').1
              (U i) (e'' i)
            let θE := Classical.choose hE
            let θE' := Classical.choose hE'
            let θE'' := Classical.choose hE''
            let over := SheafOfModules.overFunctor S.left.ringCatSheaf (U i)
            let detFrame := θE ≪≫
              over.mapIso (SheafOfModules.exteriorPowerIso (R := S.left.sheaf) r E).symm
            let detFrame' := θE' ≪≫
              over.mapIso (SheafOfModules.exteriorPowerIso (R := S.left.sheaf) r' E').symm
            let detFrame'' := θE'' ≪≫
              over.mapIso (SheafOfModules.exteriorPowerIso (R := S.left.sheaf) r'' E'').symm
            let ηE := (PresheafOfModules.sheafificationAdjunction
              (R := S.left.ringCatSheaf) (𝟙 S.left.ringCatSheaf.obj)).unit.app
                ((Scheme.Modules.toPresheafOfModules S.left ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := S.left.presheaf) r :
        S.left.Modules ⥤ S.left.PresheafOfModules).obj E)
            let ηE' := (PresheafOfModules.sheafificationAdjunction
              (R := S.left.ringCatSheaf) (𝟙 S.left.ringCatSheaf.obj)).unit.app
                ((Scheme.Modules.toPresheafOfModules S.left ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := S.left.presheaf) r' :
        S.left.Modules ⥤ S.left.PresheafOfModules).obj E')
            let ηE'' := (PresheafOfModules.sheafificationAdjunction
              (R := S.left.ringCatSheaf) (𝟙 S.left.ringCatSheaf.obj)).unit.app
                ((Scheme.Modules.toPresheafOfModules S.left ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := S.left.presheaf) r'' :
        S.left.Modules ⥤ S.left.PresheafOfModules).obj E'')
            (∀ W : Over (U i),
              θE.hom.val.app (.op W) (1 : S.left.ringCatSheaf.obj.obj (.op W.left)) =
                ηE.app (.op W.left)
                  (exteriorPower.ιMulti (S.left.presheaf.obj (.op W.left)) r
                    (fun k => (e i).hom.val.app (.op W)
                      ((SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i))
                        (ULift.up k)).val.app (.op W)
                        (1 : S.left.ringCatSheaf.obj.obj (.op W.left)))))) ∧
              (∀ W : Over (U i),
                θE'.hom.val.app (.op W) (1 : S.left.ringCatSheaf.obj.obj (.op W.left)) =
                  ηE'.app (.op W.left)
                    (exteriorPower.ιMulti (S.left.presheaf.obj (.op W.left)) r'
                      (fun k => (e' i).hom.val.app (.op W)
                        ((SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i))
                          (ULift.up k)).val.app (.op W)
                          (1 : S.left.ringCatSheaf.obj.obj (.op W.left)))))) ∧
                (∀ W : Over (U i),
                  θE''.hom.val.app (.op W) (1 : S.left.ringCatSheaf.obj.obj (.op W.left)) =
                    ηE''.app (.op W.left)
                      (exteriorPower.ιMulti (S.left.presheaf.obj (.op W.left)) r''
                        (fun k => (e'' i).hom.val.app (.op W)
                          ((SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i))
                            (ULift.up k)).val.app (.op W)
                            (1 : S.left.ringCatSheaf.obj.obj (.op W.left)))))) ∧
              detFrame.hom ≫ over.map φ.hom ≫ (D'.overTensorIso D'' (U i)).hom =
                (ρ_ (SheafOfModules.unit (S.left.ringCatSheaf.over (U i)))).inv ≫
                  (detFrame'.hom ⊗ₘ detFrame''.hom) := by
  classical
  obtain ⟨I, U, hU, e', e, e'', hCompat⟩ :=
    HodgeAtoms.determinant_multiplicative_iso_compatible_frames
      S.left r r' r'' E' E E'' f g hfg hr hseq hE' hE hE''
  obtain ⟨φ, hDet⟩ :=
    HodgeAtoms.determinant_multiplicative_iso_gluing
      S.left r r' r'' E' E E'' f g hr I U hU e' e e'' hCompat
  refine ⟨φ, I, U, hU, e', e, e'', hCompat, ?_⟩
  intro i
  let hE := (HodgeAtoms.determinant_line_bundle_invertible S.left r E).1
    (U i) (e i)
  let hE' := (HodgeAtoms.determinant_line_bundle_invertible S.left r' E').1
    (U i) (e' i)
  let hE'' := (HodgeAtoms.determinant_line_bundle_invertible S.left r'' E'').1
    (U i) (e'' i)
  exact ⟨(Classical.choose_spec hE).1, (Classical.choose_spec hE').1,
    (Classical.choose_spec hE'').1, hDet i⟩

end HodgeAtoms
