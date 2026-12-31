module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_derive
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_inverse.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_term
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.marking.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.group_square_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)

/-- The termwise cocycle law induces the derived cocycle law. -/
theorem linearizedCochainCocycle
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {K : DerivedCategory (DifferentialStackModules X)}
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d n (n + 1)))
    (e : DerivedCategory.Q.obj C ≅ K) :
    let θ := linearizedCochainDescentIso hX a hG hT C lin diff e
    (dmStackDerivedPullback a.mulWhisker hG hT).mapIso θ =
      actionGroupoidCocycleIso S G hX a K hG (smallEtaleHasDerivedCategory _) hT
        (smallEtaleHasDerivedCategory _) (equivariantLinearization_hbq S G a).symm θ := by
  intro θ
  let U := (groupSchemeActionProduct G ⟨X, toBase⟩).X
  let T := tripDom (G := G) toBase
  let p : StackInGroupoids.Hom U X := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
  let d₀ : StackInGroupoids.Hom T U := a.faceDrop
  let d₁ : StackInGroupoids.Hom T U := a.mulWhisker
  let d₂ : StackInGroupoids.Hom T U := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
  let H₀₁ : Pseudofunctor.StrongTrans.vcomp d₁ p = Pseudofunctor.StrongTrans.vcomp d₀ p :=
    a.mulWhisker_snd.trans a.faceDrop_snd.symm
  let H₀₂ : Pseudofunctor.StrongTrans.vcomp d₀ a.smul = Pseudofunctor.StrongTrans.vcomp d₂ p :=
    (equivariantLinearization_hbq S G a).symm
  let H₂₁ : Pseudofunctor.StrongTrans.vcomp d₂ a.smul = Pseudofunctor.StrongTrans.vcomp d₁ a.smul :=
    a.mul_smul.symm
  let θQ := linearizedCochainDescentIso hX a hG hT C lin diff (Iso.refl _)
  have hm : θ = (dmStackDerivedPullback p hX hG).mapIso e.symm ≪≫
        θQ ≪≫ (dmStackDerivedPullback a.smul hX hG).mapIso e :=
    Iso.ext (linearizedCochainDescentIso_marking hX a hG hT C lin diff e)
  rw [actionGroupoidCocycleIso_eq, hm]
  apply dmDerivedCocycleIso_conj hX hG hT H₀₁ H₀₂ H₂₁ e.symm θQ
  obtain ⟨j, hj, hc⟩ := dmCochainLinearizationInverse hX a hG hT C lin diff
  have hTerm_flat : IsRepresentableWith (HoldsViaSome @Flat)
      (Pseudofunctor.StrongTrans.vcomp d₀ p) := by
    change IsRepresentableWith (HoldsViaSome @Flat)
      (Pseudofunctor.StrongTrans.vcomp a.faceDrop
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩))
    rw [a.faceDrop_snd]
    exact twoFibreProductSnd_isRepresentableWith (gSqToS (S := S) (G := G)) toBase
      (gSqToS_flat (S := S) (G := G) (inferInstance : Flat G.hom))
  exact dmCochainCocycleOfSquares hX hG hT p a.smul d₀ d₁ d₂ H₀₁ H₀₂.symm H₂₁.symm
    C θQ j hc hTerm_flat (dmCochainTermCocycle hX a hG hT C lin j hj)

end HodgeAtoms
