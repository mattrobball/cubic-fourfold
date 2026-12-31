module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Read a flat pullback on an equivalent scheme chart of the source, and
push its representative back along the chart equivalence. -/
theorem bigJFixed_cap_pull (V X : Over S)
    [IsLocallyNoetherian V.left] [LocallyOfFiniteType V.hom]
    [IsLocallyNoetherian X.left] [LocallyOfFiniteType X.hom]
    (C : StackOver S) (hC : IsSeparatedDMFiniteType C)
    (hV : IsSeparatedDMFiniteType (schemeOverStack V))
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (q : StackOver.Hom (schemeOverStack V) C)
    (he : q.left.IsFiberwiseEquiv) (hp : IsProperMorphismDMStacks hV hC q)
    (χ : StackOver.Hom C (schemeOverStack X)) (hf : IsFlatMorphismDMStacks χ.left)
    (r : ℕ) (hr : IsPureRelativeDimensionDMStacks χ.left r)
    (v : V ⟶ X) [LocallyOfFiniteType v.left] [Flat v.left] [PureRelativeDimension r v.left]
    (hv : q.left.vcomp χ.left = schemeStackMap v.left)
    (k l : ℤ) (e : k + r = l) (a : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left k)
    (z : rationalChowGroup (schemeOverStack X).X k) :
    letI : V.left.Over S := ⟨V.hom⟩
    letI : X.left.Over S := ⟨X.hom⟩
    letI : LocallyOfFiniteType (V.left ↘ S) := inferInstanceAs (LocallyOfFiniteType V.hom)
    letI : LocallyOfFiniteType (X.left ↘ S) := inferInstanceAs (LocallyOfFiniteType X.hom)
    letI : v.left.IsOver S := ⟨Over.w v⟩
    (chowGroupSchemeStackHom ℂ X.left k).toIntLinearMap.baseChange ℚ z = (1 : ℚ) ⊗ₜ[ℤ] a →
    ∃ y : rationalChowGroup (schemeOverStack V).X l,
      LinearMap.lTensor ℚ (exists_addEquiv_chowGroup_schemeStack ℂ V.left l).choose.toAddMonoidHom.toIntLinearMap y =
        (1 : ℚ) ⊗ₜ[ℤ] (e ▸ HodgeAtoms.Chow.ChowGroup.flatPullback ℂ v.left r a :
          TauCeti.AlgebraicGeometry.Chow.ChowGroup V.left l) ∧
      chowProperPushforward ℂ l hV hC q hp y =
        rationalChowReindex (X := C.X) e (rationalChowFlatPullback hC hX χ hf r hr k z) := by
  intro hz
  let _ : LocallyOfFiniteType (V.left ↘ S) := inferInstanceAs (LocallyOfFiniteType V.hom)
  let _ : LocallyOfFiniteType (X.left ↘ S) := inferInstanceAs (LocallyOfFiniteType X.hom)
  let _ : v.left.IsOver S := ⟨Over.w v⟩
  subst l
  let g : StackOver.Hom (schemeOverStack V) (schemeOverStack X) :=
    Over.homMk (q.left ≫ χ.left) (by rw [Category.assoc, Over.w χ, Over.w q])
  have hg : g.left = schemeStackMap v.left := hv
  have hgf : IsFlatMorphismDMStacks g.left := hg.symm ▸ schemeStackMap_isFlatMorphismDMStacks
  have hgd : IsPureRelativeDimensionDMStacks g.left r :=
    hg.symm ▸ schemeStackMap_isPureRelativeDimensionDMStacks
  refine ⟨rationalChowFlatPullback hV hX g hgf r hgd k z, ?_, ?_⟩
  · have hc := chowGroupSchemeStackHom_flatPullback ℂ v.left r k hV hX g hg hgf hgd z
    rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ V.left] at hc
    refine hc.trans ?_
    have hz' : LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ X.left k).toIntLinearMap z =
        (1 : ℚ) ⊗ₜ[ℤ] a := hz
    rw [hz', LinearMap.lTensor_tmul]
    rfl
  · rw [rationalChowReindex_rfl]
    exact (rationalChowFlatPullback_eq_pushforward_of_equiv hV hC hX q he hp χ g
      ⟨Iso.refl _⟩ hf hgf r hr hgd k z).symm

end HodgeAtoms
