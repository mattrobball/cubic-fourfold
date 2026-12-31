module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.proper_dm_stack_chow_smooth_projective_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.scheme_point_cycle_push
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.scheme_point_cycle_span
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.scheme_point_cycle_top
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.common_cover
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.relation_lift
import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import TauCeti.AlgebraicGeometry.ResidueDegree

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Classical

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)


set_option quotPrecheck false in
local notation3 (prettyPrint := false) "PointCycle(" U ", " d ", " x ", " β ")" =>
  (∃ hx : x ∈ Chow.pointsOfDimension (Over.left U) ((d : ℕ) : ℤ),
    LinearMap.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack (Over.left U)
          ((d : ℕ) : ℤ)).choose.toAddMonoidHom.toIntLinearMap
        ((rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) ((d : ℕ) : ℤ)).choose β) =
      (1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)

/-- Every point of dimension `d` of a scheme has a point cycle. -/
private theorem exists_pointCycle (U : Over S) [AlgebraicGeometry.IsIntegral U.left]
    [IsLocallyNoetherian U.left] [IsProjective U.hom] (d : ℕ) (x : U.left)
    (hx : x ∈ Chow.pointsOfDimension U.left (d : ℤ)) :
    ∃ β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ),
      PointCycle(U, d, x, β) := by
  let c := (exists_addEquiv_cyclesOfDimension_schemeStack U.left (d : ℤ)).choose
  let b := (rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) (d : ℤ)).choose
  refine ⟨b.symm (LinearMap.lTensor ℚ c.symm.toAddMonoidHom.toIntLinearMap
    ((1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)), hx, ?_⟩
  have hcomp : c.toAddMonoidHom.toIntLinearMap.comp c.symm.toAddMonoidHom.toIntLinearMap =
      LinearMap.id := by
    ext y
    simp
  change LinearMap.lTensor ℚ c.toAddMonoidHom.toIntLinearMap (b (b.symm _)) = _
  rw [b.apply_symm_apply, ← LinearMap.lTensor_comp_apply, hcomp]
  simp

/-- A morphism from the stack of a scheme to the stack of an algebraic space is induced by a
morphism of algebraic spaces. -/
private theorem exists_algSpaceHom_of_stackHom {G : StackOver S} {M : AS}
    (π : StackOver.Hom G (StackOver.ofAlgSpace M)) (U : Over S) (h : StackOver.Hom (Rep(U)) G) :
    ∃ g : (Over.post AlgSpace.ofScheme).obj U ⟶ M,
      Nonempty (Pseudofunctor.StrongTrans.Modification (h.left.vcomp π.left)
        (HodgeAtoms.Stack.ofPresheafHom g.left.hom)) := by
  let m : yoneda.obj U.left ⟶ M.left.obj := homOfStrongTrans (h.left.vcomp π.left)
  have hm : m ≫ M.hom.hom = yoneda.map U.hom := by
    ext T t
    have h1 := StackOver.Hom.str_app π T.unop ((h.left.app ⟨T⟩).toFunctor.obj ⟨⟨t⟩⟩)
    have h2 := StackOver.Hom.str_app h T.unop ⟨⟨t⟩⟩
    exact (StackOver.ofAlgSpace_str M _).symm.trans (h1.trans h2)
  have hmod : h.left.vcomp π.left = HodgeAtoms.Stack.ofPresheafHom m :=
    strongTrans_eq_of_pt fun T x => (homOfStrongTrans_app (h.left.vcomp π.left) (op T) _).symm
  refine ⟨Over.homMk (⟨m⟩ : AlgSpace.ofScheme.obj U.left ⟶ M.left) (by ext1; exact hm), ?_⟩
  change Nonempty (Pseudofunctor.StrongTrans.Modification (h.left.vcomp π.left)
    (HodgeAtoms.Stack.ofPresheafHom m))
  rw [hmod]
  exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩

/-- The morphism of algebraic spaces induced by a map to the coarse space is unique. -/
private theorem algSpaceHom_unique {G : StackOver S} {M : AS}
    (π : StackOver.Hom G (StackOver.ofAlgSpace M)) (U : Over S)
    (h h' : StackInGroupoids.Hom (schemeStack U.left) G.X)
    (hh : Nonempty (Pseudofunctor.StrongTrans.Modification h h'))
    (g g' : (Over.post AlgSpace.ofScheme).obj U ⟶ M)
    (hg : Nonempty (Pseudofunctor.StrongTrans.Modification (h.vcomp π.left)
      (HodgeAtoms.Stack.ofPresheafHom g.left.hom)))
    (hg' : Nonempty (Pseudofunctor.StrongTrans.Modification (h'.vcomp π.left)
      (HodgeAtoms.Stack.ofPresheafHom g'.left.hom))) :
    g = g' := by
  obtain ⟨α⟩ := hh
  have hpt : h.vcomp π.left = h'.vcomp π.left :=
    strongTrans_eq_of_pt fun T x => Pseudofunctor.ofPresheaf.eq_of_hom
      ((π.left.app ⟨op T⟩).toFunctor.map ((α.app ⟨op T⟩).toNatTrans.app x))
  have e1 := strongTrans_eq_of_modification_ofAlgSpace (M := M.left) hg
  have e2 := strongTrans_eq_of_modification_ofAlgSpace (M := M.left) hg'
  have e : HodgeAtoms.Stack.ofPresheafHom g.left.hom =
      HodgeAtoms.Stack.ofPresheafHom g'.left.hom := e1.symm.trans (hpt.trans e2)
  have e3 : g.left.hom = g'.left.hom := by
    ext c x
    have := congrArg (fun η => (homOfStrongTrans η).app c x) e
    simp only [homOfStrongTrans_app] at this
    exact this
  exact Over.OverMorphism.ext (by ext1; exact e3)

/-- The Betti class in the coarse space of a rational cycle on a projective variety that maps to
it. -/
private def bettiMap {M : AS} (U : Over S) [AlgebraicGeometry.IsIntegral U.left]
    [IsLocallyNoetherian U.left] [IsProjective U.hom] (d : ℕ)
    (g : (Over.post AlgSpace.ofScheme).obj U ⟶ M) :
    rationalCycleGroupDMStack (Rep(U)) (schemeStackOver_dm_ft U).1
        (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ) →ₗ[ℚ]
      Homology ℚ (complexAlgebraicSpaceRealization.obj M) (2 * d) :=
  letI : CategoryTheory.OverClass U.left S := ⟨U.hom⟩
  letI : LocallyOfFiniteType (U.left ↘ S) := inferInstanceAs (LocallyOfFiniteType U.hom)
  (homologyMap ℚ (2 * d) (complexAlgebraicSpaceSchemeMap U g)) ∘ₗ
    (projectiveCycleClass U (d : ℤ)) ∘ₗ
    (LinearMap.baseChange ℚ (chowGroupSchemeStackHom ℂ U.left (d : ℤ)).toIntLinearMap) ∘ₗ
    (rationalChowQuotientComparison (Rep(U)) (schemeStackOver_dm_ft U)
      (d : ℤ)).exists.choose.toLinearMap ∘ₗ
    (rationalEquivalenceSubspace ℂ (Rep(U)) (schemeStackOver_dm_ft U) (d : ℤ)).mkQ

/-- Two linear identities through one auxiliary cycle give the same proportionality. -/
private theorem exists_smul_eq_of_eq_smul {A B V W : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (a : A →ₗ[ℚ] V) (b : B →ₗ[ℚ] V) (φ : A →ₗ[ℚ] W) (ψ : B →ₗ[ℚ] W) (β β' : A) (γ : B)
    (c : ℚ) (hc : c ≠ 0) (h0 : β' = c • β) (h1 : a β' = b γ) (h2 : φ β' = ψ γ) :
    ∃ (r : ℚ) (γ : B), r ≠ 0 ∧ r • a β = b γ ∧ r • φ β = ψ γ :=
  ⟨c, γ, hc, by rw [← map_smul, ← h0, h1], by rw [← map_smul, ← h0, h2]⟩

/-- The Betti class of a cycle on a projective variety is compatible with proper pushforward
between projective varieties. -/
private theorem schemeBettiClass_pushforward {M : AS} (U V : Over S)
    [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left] [IsProjective U.hom]
    [AlgebraicGeometry.IsIntegral V.left] [IsLocallyNoetherian V.left] [IsProjective V.hom]
    (p : V ⟶ U) [IsProper p.left] (q : StackOver.Hom (Rep(V)) (Rep(U)))
    (hq : q.left = schemeStackMap p.left)
    (hqp : IsProperMorphismDMStacks (schemeStackOver_dm_ft V) (schemeStackOver_dm_ft U) q)
    (g : (Over.post AlgSpace.ofScheme).obj U ⟶ M) (d : ℕ)
    (β : rationalCycleGroupDMStack (Rep(V)) (schemeStackOver_dm_ft V).1
      (schemeStackOver_dm_ft V).2.1 (schemeStackOver_dm_ft V).2.2 (d : ℤ)) :
    bettiMap U d g (cyclePushforward (schemeStackOver_dm_ft V) (schemeStackOver_dm_ft U) q hqp
        (d : ℤ) β) =
      bettiMap V d ((Over.post AlgSpace.ofScheme).map p ≫ g) β := by
  let : U.left.Over S := ⟨U.hom⟩
  let : V.left.Over S := ⟨V.hom⟩
  have : LocallyOfFiniteType (U.left ↘ S) := inferInstanceAs (LocallyOfFiniteType U.hom)
  have : LocallyOfFiniteType (V.left ↘ S) := inferInstanceAs (LocallyOfFiniteType V.hom)
  have : p.left.IsOver S := ⟨Over.w p⟩
  let eU := (rationalChowQuotientComparison (Rep(U)) (schemeStackOver_dm_ft U) (d : ℤ)).exists.choose
  let eV := (rationalChowQuotientComparison (Rep(V)) (schemeStackOver_dm_ft V) (d : ℤ)).exists.choose
  have h1 := chowProperPushforward_cycleClass (schemeStackOver_dm_ft V) (schemeStackOver_dm_ft U)
    q hqp (d : ℤ) β
  have h2 := schemeStack_chowProperPushforward ℂ V U p (d : ℤ) (schemeStackOver_dm_ft V)
    (schemeStackOver_dm_ft U) q hq hqp (eV (Submodule.Quotient.mk β))
  rw [h1] at h2
  have hcV : chowGroupSchemeStackHom ℂ V.left (d : ℤ) =
      (exists_addEquiv_chowGroup_schemeStack ℂ V.left (d : ℤ)).choose.toAddMonoidHom :=
    (chowGroupSchemeStackHom_eq_of_compat ℂ V.left (d : ℤ) _
      (exists_addEquiv_chowGroup_schemeStack ℂ V.left (d : ℤ)).choose_spec).symm
  have hcU : chowGroupSchemeStackHom ℂ U.left (d : ℤ) =
      (exists_addEquiv_chowGroup_schemeStack ℂ U.left (d : ℤ)).choose.toAddMonoidHom :=
    (chowGroupSchemeStackHom_eq_of_compat ℂ U.left (d : ℤ) _
      (exists_addEquiv_chowGroup_schemeStack ℂ U.left (d : ℤ)).choose_spec).symm
  have h3 : LinearMap.baseChange ℚ (chowGroupSchemeStackHom ℂ U.left (d : ℤ)).toIntLinearMap
        (eU (Submodule.Quotient.mk (cyclePushforward (schemeStackOver_dm_ft V)
          (schemeStackOver_dm_ft U) q hqp (d : ℤ) β))) =
      TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap
        (LinearMap.baseChange ℚ (chowGroupSchemeStackHom ℂ V.left (d : ℤ)).toIntLinearMap
          (eV (Submodule.Quotient.mk β))) := by
    rw [hcU, hcV]
    exact h2
  change homologyMap ℚ (2 * d) (complexAlgebraicSpaceSchemeMap U g)
      (projectiveCycleClass U (d : ℤ)
        (LinearMap.baseChange ℚ (chowGroupSchemeStackHom ℂ U.left (d : ℤ)).toIntLinearMap
          (eU (Submodule.Quotient.mk (cyclePushforward (schemeStackOver_dm_ft V)
            (schemeStackOver_dm_ft U) q hqp (d : ℤ) β))))) =
    homologyMap ℚ (2 * d) (complexAlgebraicSpaceSchemeMap V
        ((Over.post AlgSpace.ofScheme).map p ≫ g))
      (projectiveCycleClass V (d : ℤ)
        (LinearMap.baseChange ℚ (chowGroupSchemeStackHom ℂ V.left (d : ℤ)).toIntLinearMap
          (eV (Submodule.Quotient.mk β))))
  rw [h3, projectiveCycleClass_proper_pushforward V U p d,
    ← complexAlgebraicSpaceSchemeMap_comp U V p g]
  exact (LinearMap.congr_fun (homologyMap_comp ℚ (2 * d) (complexAnalytification.map p)
    (complexAlgebraicSpaceSchemeMap U g)) _).symm

/-- A morphism of schemes over `ℂ` induces a proper morphism of representable stacks. -/
private theorem exists_schemeStackHom (U V : Over S)
    [IsProjective U.hom] [IsProjective V.hom] (p : V ⟶ U) :
    ∃ (q : StackOver.Hom (Rep(V)) (Rep(U)))
      (_ : IsProperMorphismDMStacks (schemeStackOver_dm_ft V) (schemeStackOver_dm_ft U) q),
      q.left = schemeStackMap p.left := by
  have hcomm : (schemeStackMap p.left).vcomp (schemeStackMap U.hom) = schemeStackMap V.hom := by
    rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq, Over.w p]
  let q : StackOver.Hom (Rep(V)) (Rep(U)) := Over.homMk (schemeStackMap p.left) hcomm
  exact ⟨q, properDMStack_hom_isProper (schemeStackOver_dm_ft V) (schemeStackOver_dm_ft U)
    (schemeStackOver_isProper V) q, rfl⟩

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- Proper pushforwards of a cycle along the two sides of a 2-commutative square agree. -/
private theorem cyclePushforward_square {A B C D : StackOver S} (hA : IsSeparatedDMFiniteType A)
    (hB : IsSeparatedDMFiniteType B) (hC : IsSeparatedDMFiniteType C)
    (hD : IsSeparatedDMFiniteType D) (f₁ : StackOver.Hom A B) (g₁ : StackOver.Hom B D)
    (f₂ : StackOver.Hom A C) (g₂ : StackOver.Hom C D)
    (hf₁ : IsProperMorphismDMStacks hA hB f₁) (hg₁ : IsProperMorphismDMStacks hB hD g₁)
    (hf₂ : IsProperMorphismDMStacks hA hC f₂) (hg₂ : IsProperMorphismDMStacks hC hD g₂)
    (e : (show A.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from f₁.left.vcomp g₁.left) ≅
      f₂.left.vcomp g₂.left) (k : ℤ)
    (τ : rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 k) :
    cyclePushforward hB hD g₁ hg₁ k (cyclePushforward hA hB f₁ hf₁ k τ) =
      cyclePushforward hC hD g₂ hg₂ k (cyclePushforward hA hC f₂ hf₂ k τ) :=
  LinearMap.congr_fun
    (cyclePushforward_comp_eq_of_iso hA hB hC hD f₁ g₁ f₂ g₂ hf₁ hg₁ hf₂ hg₂ ⟨e⟩ k) τ

/-- Precomposing a map over the coarse space with a morphism of schemes. -/
private theorem modification_comp_schemeHom {G : StackOver S} {M : AS}
    (π : StackOver.Hom G (StackOver.ofAlgSpace M)) (T W : Over S) (r : T ⟶ W)
    (rS : StackOver.Hom (Rep(T)) (Rep(W))) (hr : rS.left = schemeStackMap r.left)
    (k : StackOver.Hom (Rep(W)) G) (gk : (Over.post AlgSpace.ofScheme).obj W ⟶ M)
    (hk : Nonempty (Pseudofunctor.StrongTrans.Modification (k.left.vcomp π.left)
      (HodgeAtoms.Stack.ofPresheafHom gk.left.hom))) :
    Nonempty (Pseudofunctor.StrongTrans.Modification ((rS.left.vcomp k.left).vcomp π.left)
      (HodgeAtoms.Stack.ofPresheafHom ((Over.post AlgSpace.ofScheme).map r ≫ gk).left.hom)) := by
  have e := strongTrans_eq_of_modification_ofAlgSpace (M := M.left) hk
  have e' : (rS.left.vcomp k.left).vcomp π.left =
      HodgeAtoms.Stack.ofPresheafHom ((Over.post AlgSpace.ofScheme).map r ≫ gk).left.hom :=
    strongTrans_eq_of_pt fun Y x => by
      have h1 : ∀ y, pt M.left.obj ((π.left.app ⟨op Y⟩).toFunctor.obj
          ((k.left.app ⟨op Y⟩).toFunctor.obj y)) =
          gk.left.hom.app (op Y) (pt (yoneda.obj W.left) y) := fun y =>
        congrArg (fun η => pt M.left.obj ((η.app ⟨op Y⟩).toFunctor.obj y)) e
      have h2 : pt (yoneda.obj W.left) ((rS.left.app ⟨op Y⟩).toFunctor.obj x) =
          pt (yoneda.obj T.left) x ≫ r.left := by
        rw [hr]
        rfl
      change pt M.left.obj ((π.left.app ⟨op Y⟩).toFunctor.obj
          ((k.left.app ⟨op Y⟩).toFunctor.obj ((rS.left.app ⟨op Y⟩).toFunctor.obj x))) =
        gk.left.hom.app (op Y) (pt (yoneda.obj T.left) x ≫ r.left)
      rw [h1, h2]
  rw [e']
  exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- Two projective varieties over the same point of the stack: the fundamental cycle of the
first, its pushforward and Betti class are multiples of those of a cycle on the second. -/
private theorem exists_cycle_compare {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    (hproper : dmFiniteTypeProperStacks.IsProperStack G)
    {M : AS} (π : StackOver.Hom G (StackOver.ofAlgSpace M))
    (U U' : Over S) [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left]
    [IsProjective U.hom] [AlgebraicGeometry.IsIntegral U'.left] [IsLocallyNoetherian U'.left]
    [IsProjective U'.hom] (h : StackOver.Hom (Rep(U)) G) (h' : StackOver.Hom (Rep(U')) G)
    (hp : IsProperMorphismDMStacks (schemeStackOver_dm_ft U) hG h)
    (hp' : IsProperMorphismDMStacks (schemeStackOver_dm_ft U') hG h')
    (g : (Over.post AlgSpace.ofScheme).obj U ⟶ M)
    (hg : Nonempty (Pseudofunctor.StrongTrans.Modification (h.left.vcomp π.left)
      (HodgeAtoms.Stack.ofPresheafHom g.left.hom)))
    (g' : (Over.post AlgSpace.ofScheme).obj U' ⟶ M)
    (hg' : Nonempty (Pseudofunctor.StrongTrans.Modification (h'.left.vcomp π.left)
      (HodgeAtoms.Stack.ofPresheafHom g'.left.hom)))
    (hpt : StackPoints.ofScheme h.left (genericPoint U.left) =
      StackPoints.ofScheme h'.left (genericPoint U'.left))
    (d : ℕ) (β : rationalCycleGroupDMStack (Rep(U)) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ))
    (hβ : PointCycle(U, d, genericPoint U.left, β)) :
    ∃ (r : ℚ) (γ : rationalCycleGroupDMStack (Rep(U')) (schemeStackOver_dm_ft U').1
        (schemeStackOver_dm_ft U').2.1 (schemeStackOver_dm_ft U').2.2 (d : ℤ)), r ≠ 0 ∧
      r • cyclePushforward (schemeStackOver_dm_ft U) hG h hp (d : ℤ) β =
        cyclePushforward (schemeStackOver_dm_ft U') hG h' hp' (d : ℤ) γ ∧
      r • bettiMap U d g β = bettiMap U' d g' γ := by
  obtain ⟨hd, -⟩ := id hβ
  obtain ⟨T, _, _, _, p, q, _, _, hTd, hpgen, hmod⟩ :=
    exists_common_cover_over_point hG U U' h h' hpt d hd
  obtain ⟨τ, hτ⟩ := exists_pointCycle T d (genericPoint T.left) hTd
  obtain ⟨pS, hpS, hpSl⟩ := exists_schemeStackHom U T p
  obtain ⟨qS, hqS, hqSl⟩ := exists_schemeStackHom U' T q
  have hgen : p.left (genericPoint T.left) ∈ Chow.pointsOfDimension U.left (d : ℤ) := by
    rw [hpgen]
    exact hd
  have hβ' : PointCycle(U, d, p.left (genericPoint T.left), β) := by
    revert hgen
    rw [hpgen]
    intro _
    exact hβ
  obtain ⟨hres, hpush⟩ := schemePointCycle_pushforward U T p pS hpSl hpS d
    (genericPoint T.left) hgen τ hτ β hβ'
  obtain ⟨eiso⟩ := hmod
  have esq : Nonempty ((show (schemeStack T.left).toSchPseudofunctor ⟶ G.X.toSchPseudofunctor from
      pS.left.vcomp h.left) ≅ qS.left.vcomp h'.left) := by
    rw [hpSl, hqSl]
    exact ⟨eiso⟩
  obtain ⟨esq⟩ := esq
  have hcyc := cyclePushforward_square (schemeStackOver_dm_ft T) (schemeStackOver_dm_ft U)
    (schemeStackOver_dm_ft U') hG pS h qS h' hpS hp hqS hp' esq (d : ℤ) τ
  have hgT : (Over.post AlgSpace.ofScheme).map p ≫ g = (Over.post AlgSpace.ofScheme).map q ≫ g' :=
    algSpaceHom_unique π T (pS.left.vcomp h.left) (qS.left.vcomp h'.left) ⟨esq.hom.as⟩ _ _
      (modification_comp_schemeHom π T U p pS hpSl h g hg)
      (modification_comp_schemeHom π T U' q qS hqSl h' g' hg')
  have hbetti : bettiMap U d g
        (cyclePushforward (schemeStackOver_dm_ft T) (schemeStackOver_dm_ft U) pS hpS (d : ℤ) τ) =
      bettiMap U' d g'
        (cyclePushforward (schemeStackOver_dm_ft T) (schemeStackOver_dm_ft U') qS hqS (d : ℤ) τ) := by
    rw [schemeBettiClass_pushforward U T p pS hpSl hpS g d τ,
      schemeBettiClass_pushforward U' T q qS hqSl hqS g' d τ, hgT]
  exact exists_smul_eq_of_eq_smul
    (cyclePushforward (schemeStackOver_dm_ft U) hG h hp (d : ℤ))
    (cyclePushforward (schemeStackOver_dm_ft U') hG h' hp' (d : ℤ))
    (bettiMap U d g) (bettiMap U' d g') β _ _ _ (Nat.cast_ne_zero.mpr hres) hpush hcyc hbetti

/-- A point of dimension `d` of a projective variety is the generic point of a projective
subvariety of dimension `d`. -/
private theorem exists_subvariety (U : Over S) [AlgebraicGeometry.IsIntegral U.left]
    [IsLocallyNoetherian U.left] [IsProjective U.hom] (d : ℕ) (x : U.left)
    (hx : x ∈ Chow.pointsOfDimension U.left (d : ℤ)) :
    ∃ (V : Over S) (_ : AlgebraicGeometry.IsIntegral V.left) (_ : IsLocallyNoetherian V.left)
      (_ : IsProjective V.hom) (i : V ⟶ U) (_ : AlgebraicGeometry.IsClosedImmersion i.left),
      i.left (genericPoint V.left) = x ∧
        genericPoint V.left ∈ Chow.pointsOfDimension V.left (d : ℤ) := by
  let ci := AlgebraicGeometry.cycleComponentι U.left x
  let V : Over S := Over.mk (ci ≫ U.hom)
  have : AlgebraicGeometry.IsIntegral V.left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (AlgebraicGeometry.cycleComponent U.left x))
  have : LocallyOfFiniteType V.hom := inferInstanceAs (LocallyOfFiniteType (ci ≫ U.hom))
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  have : IsProjective V.hom := HodgeAtoms.closedSubscheme_isProjective ℂ U.hom ci
  let i : V ⟶ U := Over.homMk ci rfl
  have : AlgebraicGeometry.IsClosedImmersion i.left :=
    inferInstanceAs (AlgebraicGeometry.IsClosedImmersion ci)
  have hgen : i.left (genericPoint V.left) = x :=
    HodgeAtoms.Chow.cycleComponentι_genericPoint x
  refine ⟨V, ‹_›, ‹_›, ‹_›, i, ‹_›, hgen, ?_⟩
  let : U.left.Over S := ⟨U.hom⟩
  let : V.left.Over S := ⟨V.hom⟩
  have : LocallyOfFiniteType (U.left ↘ S) := inferInstanceAs (LocallyOfFiniteType U.hom)
  have : LocallyOfFiniteType (V.left ↘ S) := inferInstanceAs (LocallyOfFiniteType V.hom)
  have : i.left.IsOver S := ⟨Over.w i⟩
  have hres : i.left.residueDegree (genericPoint V.left) ≠ 0 := by
    rw [Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]
    exact one_ne_zero
  have hh := TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero ℂ
    i.left hres
  rw [hgen] at hh
  obtain ⟨n, hn, hnd⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hx
  exact TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨n, hh ▸ hn, hnd⟩

/-- A composite of proper morphisms of stacks, with its pushforward. -/
private theorem exists_properComp {A B D : StackOver S} (hA : IsSeparatedDMFiniteType A)
    (hB : IsSeparatedDMFiniteType B) (hD : IsSeparatedDMFiniteType D)
    (f : StackOver.Hom A B) (g : StackOver.Hom B D)
    (hf : IsProperMorphismDMStacks hA hB f) (hg : IsProperMorphismDMStacks hB hD g) (k : ℤ)
    (τ : rationalCycleGroupDMStack A hA.1 hA.2.1 hA.2.2 k) :
    ∃ (c : StackOver.Hom A D) (hc : IsProperMorphismDMStacks hA hD c),
      c.left = f.left.vcomp g.left ∧
        cyclePushforward hA hD c hc k τ =
          cyclePushforward hB hD g hg k (cyclePushforward hA hB f hf k τ) := by
  have hc : IsProperMorphismDMStacks hA hD (show A.toOver ⟶ D.toOver from f ≫ g) :=
    dmStackProperComposition hA hB hD f g hf hg
  exact ⟨_, hc, rfl, LinearMap.congr_fun
    ((properCyclePushforwardFunctoriality A hA k).2 B D hB hD f g hf hg hc) τ⟩

variable {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
variable (hproper : dmFiniteTypeProperStacks.IsProperStack G)
variable {M : AS} (π : StackOver.Hom G (StackOver.ofAlgSpace M))
variable (hcoarse : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 M.left π.left)
variable (d : ℕ)

include hproper hcoarse

/-- The rational homological cycle class of a proper DM stack is determined on the
projective generators by the proper pushforward of their Betti cycle classes. -/
theorem properDMStackBettiCycleClass_existsUnique :
    ∃! cycleClass : rationalChowGroup G.X (d : ℤ) →ₗ[ℚ]
        Homology ℚ (complexAlgebraicSpaceRealization.obj M) (2 * d),
      ∀ (U : Over S) [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left]
        [IsProjective U.hom]
        (f : StackOver.Hom (Rep(U)) G)
        (g : (Over.post AlgSpace.ofScheme).obj U ⟶ M)
        (_ : Nonempty (Pseudofunctor.StrongTrans.Modification (f.left.vcomp π.left)
            (HodgeAtoms.Stack.ofPresheafHom g.left.hom)))
        (a : rationalChowGroup (schemeStack U.left) (d : ℤ)),
        letI : U.left.Over S := ⟨U.hom⟩
        letI : LocallyOfFiniteType (U.left ↘ S) := inferInstanceAs (LocallyOfFiniteType U.hom)
        cycleClass (chowProperPushforward ℂ (d : ℤ) (schemeStackOver_dm_ft U) hG f
          (properDMStack_hom_isProper (schemeStackOver_dm_ft U) hG (schemeStackOver_isProper U) f) a) =
          homologyMap ℚ (2 * d) (complexAlgebraicSpaceSchemeMap U g)
            (projectiveCycleClass U (d : ℤ)
              ((LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ U.left (d : ℤ)).toIntLinearMap) a)) := by
  have hmap := exists_algSpaceHom_of_stackHom π
  choose gOf hgOf using hmap
  have hpr : ∀ (U : Over S) [IsProjective U.hom] (h : StackOver.Hom (Rep(U)) G),
      IsProperMorphismDMStacks (schemeStackOver_dm_ft U) hG h := fun U _ h =>
    properDMStack_hom_isProper (schemeStackOver_dm_ft U) hG (schemeStackOver_isProper U) h
  -- the reference data of an integral closed substack
  let Ref : {W : IntegralSubstack.IntegralClosedSubstack G //
      W.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) ∧ 0 ≤ (d : ℤ)} →
      Homology ℚ (complexAlgebraicSpaceRealization.obj M) (2 * d) → Prop := fun V v =>
    ∃ (U : Over S) (_ : AlgebraicGeometry.IsIntegral U.left) (_ : IsLocallyNoetherian U.left)
      (_ : IsProjective U.hom) (h : StackOver.Hom (Rep(U)) G)
      (β : rationalCycleGroupDMStack (Rep(U)) (schemeStackOver_dm_ft U).1
        (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ)) (c : ℚ),
      c ≠ 0 ∧ PointCycle(U, d, genericPoint U.left, β) ∧
        cyclePushforward (schemeStackOver_dm_ft U) hG h (hpr U h) (d : ℤ) β =
          c • Finsupp.single V 1 ∧
        v = c⁻¹ • bettiMap U d (gOf U h) β
  let Λ : rationalCycleGroupDMStack G hG.1 hG.2.1 hG.2.2 (d : ℤ) →ₗ[ℚ]
      Homology ℚ (complexAlgebraicSpaceRealization.obj M) (2 * d) :=
    Finsupp.linearCombination ℚ (fun V => if H : ∃ v, Ref V v then H.choose else 0)
  have hfund : ∀ (U : Over S) [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left]
      [IsProjective U.hom] (h : StackOver.Hom (Rep(U)) G)
      (β : rationalCycleGroupDMStack (Rep(U)) (schemeStackOver_dm_ft U).1
        (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ)),
      PointCycle(U, d, genericPoint U.left, β) →
        bettiMap U d (gOf U h) β =
          Λ (cyclePushforward (schemeStackOver_dm_ft U) hG h (hpr U h) (d : ℤ) β) := by
    intro U _ _ _ h β hβ
    obtain ⟨hd, -⟩ := id hβ
    obtain ⟨e, hed, T, _, _, _, h', hp', c, V, hTe, hpt, hc, hpush⟩ :=
      exists_reference_of_image_point hG hproper U h d hd
    obtain ⟨βT, hβT⟩ := exists_pointCycle T e (genericPoint T.left) hTe
    rcases lt_or_eq_of_le hed with hlt | heq
    · obtain ⟨r, γ, hr, h1, h2⟩ := exists_cycle_compare hG hproper π U T h h' (hpr U h) hp'
        (gOf U h) (hgOf U h) (gOf T h') (hgOf T h') hpt.symm d β hβ
      have hγ : γ = 0 := (schemePointCycle_top T d e hTe γ).1 hlt
      rw [hγ, map_zero] at h1 h2
      have h3 := (smul_eq_zero.mp h1).resolve_left hr
      have h4 := (smul_eq_zero.mp h2).resolve_left hr
      rw [h3, h4, map_zero]
    · subst heq
      have hex : ∃ v, Ref V v :=
        ⟨_, T, ‹_›, ‹_›, ‹_›, h', βT, c, hc, hβT, hpush βT hβT, rfl⟩
      have hΛV : Λ (Finsupp.single V 1) = hex.choose := by
        simp only [Λ, Finsupp.linearCombination_single, one_smul, dite_eq_left hex]
      obtain ⟨U₂, _, _, _, h₂, β₂, c₂, hc₂, hβ₂, hpush₂, hv⟩ := hex.choose_spec
      have hpt₂ := image_point_eq_of_pushforward hG U₂ T h₂ h' (hpr U₂ h₂) hp' e V c₂ c hc₂ hc
        β₂ hβ₂ hpush₂ βT hβT (hpush βT hβT)
      obtain ⟨r, γ, hr, h1, h2⟩ := exists_cycle_compare hG hproper π U U₂ h h₂ (hpr U h)
        (hpr U₂ h₂) (gOf U h) (hgOf U h) (gOf U₂ h₂) (hgOf U₂ h₂)
        (hpt.symm.trans hpt₂.symm) e β hβ
      obtain ⟨hd₂, -⟩ := id hβ₂
      obtain ⟨s, hs⟩ := (schemePointCycle_top U₂ e e hd₂ γ).2 rfl β₂ hβ₂
      rw [hs, map_smul, hpush₂] at h1
      rw [hs, map_smul] at h2
      have h3 : cyclePushforward (schemeStackOver_dm_ft U) hG h (hpr U h) (e : ℤ) β =
          (r⁻¹ * s * c₂) • Finsupp.single V 1 := by
        rw [mul_assoc, mul_smul, mul_smul, ← h1, inv_smul_smul₀ hr]
      rw [h3, map_smul, hΛV, hv, smul_smul]
      have h4 : r⁻¹ * s * c₂ * c₂⁻¹ = r⁻¹ * s := by
        rw [mul_assoc, mul_inv_cancel₀ hc₂, mul_one]
      rw [h4, mul_smul, ← h2, inv_smul_smul₀ hr]
  have hall : ∀ (U : Over S) [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left]
      [IsProjective U.hom] (h : StackOver.Hom (Rep(U)) G),
      bettiMap U d (gOf U h) =
        Λ ∘ₗ cyclePushforward (schemeStackOver_dm_ft U) hG h (hpr U h) (d : ℤ) := by
    intro U _ _ _ h
    refine LinearMap.ext_on (schemePointCycle_span U d) ?_
    rintro β ⟨x, hβ⟩
    obtain ⟨hx, -⟩ := id hβ
    obtain ⟨V, _, _, _, i, _, hgen, hVd⟩ := exists_subvariety U d x hx
    obtain ⟨τ, hτ⟩ := exists_pointCycle V d (genericPoint V.left) hVd
    obtain ⟨iS, hiS, hiSl⟩ := exists_schemeStackHom U V i
    have hpx : i.left (genericPoint V.left) ∈ Chow.pointsOfDimension U.left (d : ℤ) := by
      rw [hgen]
      exact hx
    have hβ' : PointCycle(U, d, i.left (genericPoint V.left), β) := by
      revert hpx
      rw [hgen]
      intro _
      exact hβ
    obtain ⟨-, hpush⟩ := schemePointCycle_pushforward U V i iS hiSl hiS d
      (genericPoint V.left) hpx τ hτ β hβ'
    have h1 : i.left.residueDegree (genericPoint V.left) = 1 :=
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks _ _
    rw [h1, Nat.cast_one, one_smul] at hpush
    obtain ⟨c, hc, hcl, hcpush⟩ := exists_properComp (schemeStackOver_dm_ft V)
      (schemeStackOver_dm_ft U) hG iS h hiS (hpr U h) (d : ℤ) τ
    have hgc : gOf V c = (Over.post AlgSpace.ofScheme).map i ≫ gOf U h := by
      refine algSpaceHom_unique π V c.left c.left
        ⟨Pseudofunctor.StrongTrans.Modification.id _⟩ _ _ (hgOf V c) ?_
      rw [hcl]
      exact modification_comp_schemeHom π V U i iS hiSl h (gOf U h) (hgOf U h)
    have h2 := schemeBettiClass_pushforward U V i iS hiSl hiS (gOf U h) d τ
    rw [hpush, ← hgc, hfund V c τ hτ, hcpush, hpush] at h2
    rw [LinearMap.comp_apply]
    exact h2
  have hrel : rationalEquivalenceSubspace ℂ G hG (d : ℤ) ≤ LinearMap.ker Λ := by
    refine (rationalEquivalence_le_span_scheme_pushforwards hG hproper d).trans ?_
    rw [Submodule.span_le]
    rintro z ⟨U, _, _, h, hp, β, hβ, rfl⟩
    haveI : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
    have h1 := LinearMap.congr_fun (hall U h) β
    have h2 : (rationalEquivalenceSubspace ℂ (Rep(U)) (schemeStackOver_dm_ft U) (d : ℤ)).mkQ β = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hβ
    have h0 : bettiMap U d (gOf U h) β = 0 := by
      unfold bettiMap
      simp only [LinearMap.comp_apply, h2, map_zero]
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact h1.symm.trans h0
  let eG := (rationalChowQuotientComparison G hG (d : ℤ)).exists.choose
  refine existsUnique_of_exists_of_unique ?_ ?_
  · refine ⟨(rationalEquivalenceSubspace ℂ G hG (d : ℤ)).liftQ Λ hrel ∘ₗ eG.symm.toLinearMap, ?_⟩
    intro U _ _ _ f g hg a
    let eU := (rationalChowQuotientComparison (Rep(U)) (schemeStackOver_dm_ft U) (d : ℤ)).exists.choose
    obtain ⟨β, hβ⟩ := Submodule.mkQ_surjective _ (eU.symm a)
    have ha : a = eU (Submodule.Quotient.mk β) := by
      rw [← Submodule.mkQ_apply, hβ, eU.apply_symm_apply]
    have hgg : gOf U f = g := algSpaceHom_unique π U f.left f.left ⟨Pseudofunctor.StrongTrans.Modification.id _⟩ _ _ (hgOf U f) hg
    have h1 := chowProperPushforward_cycleClass (schemeStackOver_dm_ft U) hG f
      (hpr U f) (d : ℤ) β
    have h2 : bettiMap U d (gOf U f) β =
        Λ (cyclePushforward (schemeStackOver_dm_ft U) hG f (hpr U f) (d : ℤ) β) :=
      LinearMap.congr_fun (hall U f) β
    rw [ha, h1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eG.symm_apply_apply,
      Submodule.liftQ_apply, ← h2, hgg]
    rfl
  · intro l₁ l₂ hl₁ hl₂
    refine LinearMap.ext fun a => ?_
    obtain ⟨m, c, T, _, _, _, _, f, t, -, ha⟩ :=
      properDMStackChow_smoothProjective_generators G hG hproper d a
    rw [ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    have := ‹∀ i, AlgebraicGeometry.IsIntegral (T i).left› i
    have := ‹∀ i, IsLocallyNoetherian (T i).left› i
    have := ‹∀ i, IsProjective (T i).hom› i
    rw [hl₁ (T i) (f i) (gOf (T i) (f i)) (hgOf (T i) (f i)) (t i),
      hl₂ (T i) (f i) (gOf (T i) (f i)) (hgOf (T i) (f i)) (t i)]

/-- The rational Betti cycle-class map on a proper DM stack, realized on the
analytic coarse space. The proper Chow pushforward in the defining property
retains the rational weights of stack stabilizers. -/
@[blueprint "proper_dm_stack_betti_cycle_class"]
def properDMStackBettiCycleClass :
    rationalChowGroup G.X (d : ℤ) →ₗ[ℚ] Homology ℚ (complexAlgebraicSpaceRealization.obj M) (2 * d) :=
  (properDMStackBettiCycleClass_existsUnique hG hproper π hcoarse d).exists.choose

/-- Compatibility of the chosen rational Betti class with proper pushforward
from a projective scheme to the proper DM stack. -/
theorem properDMStackBettiCycleClass_pushforward
    (U : Over S) [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left]
    [IsProjective U.hom]
    (f : StackOver.Hom (Rep(U)) G) (g : (Over.post AlgSpace.ofScheme).obj U ⟶ M)
    (hg : Nonempty (Pseudofunctor.StrongTrans.Modification (f.left.vcomp π.left)
      (HodgeAtoms.Stack.ofPresheafHom g.left.hom)))
    (a : rationalChowGroup (schemeStack U.left) (d : ℤ)) :
    letI : U.left.Over S := ⟨U.hom⟩
    letI : LocallyOfFiniteType (U.left ↘ S) := inferInstanceAs (LocallyOfFiniteType U.hom)
    properDMStackBettiCycleClass hG hproper π hcoarse d
      (chowProperPushforward ℂ (d : ℤ) (schemeStackOver_dm_ft U) hG f
        (properDMStack_hom_isProper (schemeStackOver_dm_ft U) hG (schemeStackOver_isProper U) f) a) =
      homologyMap ℚ (2 * d) (complexAlgebraicSpaceSchemeMap U g)
        (projectiveCycleClass U (d : ℤ)
          ((LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ U.left (d : ℤ)).toIntLinearMap) a)) := by
  exact (properDMStackBettiCycleClass_existsUnique hG hproper π hcoarse d).exists.choose_spec U f g hg a

end HodgeAtoms.Stack
