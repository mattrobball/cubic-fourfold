module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_factorization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.identity_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso

public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S T : Sheaf K CommRingCat.{u + 1}}

/-- Suppose `p` is isomorphic to `f` followed by a change of structure sheaf.
The adjoint of the inverse comparison of pullbacks takes a generator for `f` at
a point `t` to the generator for `p` at the corresponding point `t'`. -/
theorem traceKernel_factored_generator_of_point
    (p : RingedToposMorphism R T) (f : RingedToposMorphism R S) (β : S ⟶ T)
    (σ : RingedToposMorphism.Iso p (f.comp (ringedToposMorphismOfRingMap β)))
    (M : SheafOfModules.{u + 1} (ringCatSheaf R)) {V : C} {U : D}
    (t : (f.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (t' : (p.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (ht : (σ.toGeometricIso.alpha.hom.app
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op U) t' = t)
    (x : M.val.obj (op V)) :
    ((((modulePullbackDirectImageAdjunction S T (ringedToposMorphismOfRingMap β)).homEquiv _ _)
      ((modulePullbackTwoIso σ).app M ≪≫
        (modulePullbackCompIso f (ringedToposMorphismOfRingMap β)).app M).inv).val.app
          (op U)).hom (modulePullbackPointValue f M t x) =
      modulePullbackPointValue p M t' x := by
  refine (modulePullback_homEquiv_tautological β _ _ _ _).trans ?_
  have h₁ := modulePullbackPointValue_compIso_inv f (ringedToposMorphismOfRingMap β) M t
    (((sheafificationAdjunction K (Type (u + 1))).unit.app (yoneda.obj U)).app (op U) (𝟙 U)) x
  have h₂ := modulePullbackPointValue_twoIso_inv σ M t' x
  have h₃ := sheafifiedYoneda_symm_tautological
    (f.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))) t
  refine (congrArg (((modulePullbackTwoIso σ).inv.app M).val.app (op U)).hom h₁).trans ?_
  refine Eq.trans ?_ h₂
  exact congrArg (fun z => (((modulePullbackTwoIso σ).inv.app M).val.app (op U)).hom
    (modulePullbackPointValue (f.comp (ringedToposMorphismOfRingMap β)) M z x)) (h₃.trans ht.symm)

end HodgeAtoms.Stack
