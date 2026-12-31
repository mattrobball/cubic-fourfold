module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear

/-!
# Pullback of sections over affine charts is extension of scalars
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

section

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

/-- The universal property of pullback of sections over affine charts, stated for the module
pullback functor. -/
private theorem existsUnique_sectionPullbackPub {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (O(X))) (hM : M.IsQuasicoherent)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    (Q : Type (u + 1)) [AddCommGroup Q] [Module (globalFunctions W.V.obj) Q]
    (g : M.val.obj (op V) → Q) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (a : globalFunctions V.V.obj) (x : M.val.obj (op V)),
      g (chartRingSection X V a • x) = globalFunctionsMap s.1.hom a • g x) :
    ∃! g' : ((modulePullback _ _ Φ(f, hX, hY)).obj M).val.obj (op W) → Q,
      (∀ x y, g' (x + y) = g' x + g' y) ∧
      (∀ (h : globalFunctions W.V.obj) z, g' (chartRingSection Y W h • z) = h • g' z) ∧
      ∀ m, g' (etaleSectionPullbackPub f hX hY M V W s m) = g m :=
  etaleSectionPullback_existsUnique f hX hY M hM V hV W hW s Q g hadd hsmul

end

/-- The pullback of sections along a section pair, seen as a map of modules over rings which
identify with the functions on the two charts, has the universal property of extension of
scalars. -/
theorem chartPullback_extensionOfScalars {X X' : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (M : SheafOfModules.{u + 1} (O(X))) (hM : M.IsQuasicoherent)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (s : (sectionPairPresheaf φ V hX hX').obj (op W))
    {A B : Type u} [CommRing A] [CommRing B]
    (θ : A ≃+* globalFunctions V.V.obj) (θ' : B ≃+* globalFunctions W.V.obj) (a : A →+* B)
    (ha : ∀ r, globalFunctionsMap s.1.hom (θ r) = θ' (a r))
    [Module A (M.val.obj (op V))]
    [Module B (((modulePullback _ _ Φ(φ, hX, hX')).obj M).val.obj (op W))]
    (hsM : ∀ (r : A) (n : M.val.obj (op V)), r • n = chartRingSection X V (θ r) • n)
    (hsW : ∀ (r : B) (w : ((modulePullback _ _ Φ(φ, hX, hX')).obj M).val.obj (op W)),
      r • w = chartRingSection X' W (θ' r) • w) :
    (∀ x y, etaleSectionPullbackPub φ hX hX' M V W s (x + y) =
        etaleSectionPullbackPub φ hX hX' M V W s x +
          etaleSectionPullbackPub φ hX hX' M V W s y) ∧
      (∀ (r : A) n, etaleSectionPullbackPub φ hX hX' M V W s (r • n) =
        a r • etaleSectionPullbackPub φ hX hX' M V W s n) ∧
      ∀ (Q : Type (u + 1)) [AddCommGroup Q] [Module B Q] (g : M.val.obj (op V) → Q),
        (∀ x y, g (x + y) = g x + g y) → (∀ (r : A) n, g (r • n) = a r • g n) →
        ∃! g' : ((modulePullback _ _ Φ(φ, hX, hX')).obj M).val.obj (op W) → Q,
          (∀ x y, g' (x + y) = g' x + g' y) ∧ (∀ (r : B) z, g' (r • z) = r • g' z) ∧
          ∀ n, g' (etaleSectionPullbackPub φ hX hX' M V W s n) = g n := by
  have hsmulPb : ∀ (r : A) (n : M.val.obj (op V)),
      etaleSectionPullbackPub φ hX hX' M V W s (r • n) =
        a r • etaleSectionPullbackPub φ hX hX' M V W s n := fun r n => by
    rw [hsM, etaleSectionPullbackPub_smul, ha, hsW]
  have huniv := existsUnique_sectionPullbackPub φ hX hX' M hM V hV W hW s
  have hadd : ∀ x y, etaleSectionPullbackPub φ hX hX' M V W s (x + y) =
      etaleSectionPullbackPub φ hX hX' M V W s x +
        etaleSectionPullbackPub φ hX hX' M V W s y :=
    etaleSectionPullbackPub_add φ hX hX' M V W s
  refine ⟨hadd, hsmulPb, fun Q _ _ g hgadd hgs => ?_⟩
  letI : Module (globalFunctions W.V.obj) Q := Module.compHom Q θ'.symm.toRingHom
  have hQ : ∀ (h : globalFunctions W.V.obj) (q : Q), h • q = θ'.symm h • q := fun _ _ => rfl
  obtain ⟨g', ⟨h₁, h₂, h₃⟩, huniq⟩ := huniv Q g hgadd (fun h n => by
    have e : chartRingSection X V h • n = θ.symm h • n := by
      rw [hsM, θ.apply_symm_apply]
    rw [e, hgs, hQ, ← θ.apply_symm_apply h, ha, θ.apply_symm_apply h, θ'.symm_apply_apply])
  refine ⟨g', ⟨h₁, fun r z => ?_, h₃⟩, fun g'' h'' => huniq g'' ⟨h''.1, fun h z => ?_, h''.2.2⟩⟩
  · rw [hsW, h₂, hQ, θ'.symm_apply_apply]
  · have e : chartRingSection X' W h • z = θ'.symm h • z := by
      rw [hsW, θ'.apply_symm_apply]
    rw [e, h''.2.1, hQ]

end HodgeAtoms.Stack
