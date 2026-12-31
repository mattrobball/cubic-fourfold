module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_unit
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_cocycle
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded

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

/-- A termwise action on a marked complex induces compatible derived descent. -/
theorem linearizedCochainDescent
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {K : DerivedCategory (DifferentialStackModules X)}
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d n (n + 1)))
    (e : DerivedCategory.Q.obj C ≅ K)
    (hp : PerfectAmplitudeComplex X hX K) :
    ∃ desc : EquivariantActionGroupoidDescent S G hX a K hG (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _),
      CochainPresentationCompatSquare hX a hG hT desc C lin diff e ∧
      desc.descentIso = linearizedCochainDescentIso hX a hG hT C lin diff e := by
  have hq := (isDmSmallQcoh_iff hX K).mpr (perfectAmplitudeComplex_qc_bounded hX K hp).1
  unfold IsDmSmallQcoh at hq
  let desc : EquivariantActionGroupoidDescent S G hX a K hG (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _) :=
    { quasicoherent := hq
      descentIso := linearizedCochainDescentIso hX a hG hT C lin diff e
      faceDropAction := (equivariantLinearization_hbq S G a).symm
      descentCocycle := linearizedCochainCocycle hX a hG hT C lin diff e
      descentUnit := linearizedCochainUnit hX a hG hT C lin diff e }
  exact ⟨desc, linearizedCochainCompat hX a hG hT C lin diff e desc rfl, rfl⟩

end HodgeAtoms
