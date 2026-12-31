module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.carrier_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dense_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "M" => Pseudofunctor.CoGrothendieck.map

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism on a covering section descends if both bundles have
the same scalar action along the kernel of the projection. -/
theorem bigJFixed_section_descent {A B : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom A B) (j : StackInGroupoids.Hom B A)
    (η : (show B.toSchPseudofunctor ⟶ B.toSchPseudofunctor from j.vcomp p) ≅
      Pseudofunctor.StrongTrans.id _)
    (hd : (inducedFunctor (M j).obj).IsCoverDense
      ((Pseudofunctor.CoGrothendieck.forget A.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology))
    (L N : StackFiniteLocallyFreeModule A)
    (φ : (stackFiniteLocallyFree_pullback j L).carrier ≅
      (stackFiniteLocallyFree_pullback j N).carrier)
    (hs : ∀ x, ∀ a : (M j).obj x ⟶ (M j).obj x, ∀ ha : a.base = 𝟙 _,
      (M p).map a = 𝟙 _ → ∃ r, bigJFixed_scalar_action L a ha r ∧
        bigJFixed_scalar_action N a ha r) :
    Nonempty (L.carrier ≅ N.carrier) := by
  let e := eqToIso (stackFiniteLocallyFree_pullback_carrier_val j L).symm ≪≫
    (SheafOfModules.forget _).mapIso φ ≪≫
    eqToIso (stackFiniteLocallyFree_pullback_carrier_val j N)
  refine bigJFixed_dense_iso (M j).obj hd L.carrier N.carrier
    (fun x => (PresheafOfModules.evaluation _ (op x)).mapIso e) ?_
  intro x y g m
  let i := coGrothendieckMapIso η
  let f : x ⟶ y := i.inv.app x ≫ (M p).map g ≫ i.hom.app y
  have hp : (M p).map ((M j).map f) = (M p).map g := by
    rw [← map_vcomp_map]
    apply (cancel_mono (i.hom.app y)).mp
    refine (i.hom.naturality f).trans ?_
    erw [Pseudofunctor.CoGrothendieck.map_id_map]
    dsimp only [f]
    rw [i.hom_inv_id_app_assoc]
  have hb : 𝟙 x.base ≫ ((M j).map f).base = g.base := by
    rw [Category.id_comp]
    have hx := congrArg Pseudofunctor.CoGrothendieck.Hom.base hp
    exact hx
  obtain ⟨a, ha, hag⟩ := StackBigFlatSite.factor_over _ A.isGroupoid g ((M j).map f) _ hb
  have hpa : (M p).map a = 𝟙 _ := by
    apply eq_of_comp_eq_of_base_eq _ B.isGroupoid _ _ ((M p).map ((M j).map f)) ha
    rw [← Functor.map_comp, hag, Category.id_comp, hp]
  obtain ⟨r, hr, hr'⟩ := hs x a ha hpa
  rw [← hag, op_comp, PresheafOfModules.map_comp_apply, PresheafOfModules.map_comp_apply,
    bigJFixed_carrier_scalar L a ha r hr, bigJFixed_carrier_scalar N a ha r hr',
    gammaSmul'_def, gammaSmul'_def, map_smul]
  exact congrArg (_ • ·) (PresheafOfModules.naturality_apply e.hom f.op m)

end HodgeAtoms
