module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal

universe w

set_option hygiene false in
set_option quotPrecheck false in
/-- The ring map `φ` as a map to the direct image along the identity. -/
local notation "RingMap" J:max φ:max B:max =>
  ((sheafCompose J (forget₂ CommRingCat RingCat.{w+1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w+1} J).inv.app (ringCatSheaf B))

/-- The cone square after pullback is determined in degree minus one by
its values on the classes of local ideal sections at generalized points. -/
theorem conormalCone_siteGenerators
    {C D : Type (w + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w+1})]
    [HasWeakSheafify J AddCommGrpCat.{w+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    [HasSheafify K AddCommGrpCat.{w+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{w+1}]
    {A B : Sheaf J CommRingCat.{w+1}} {A' B' : Sheaf K CommRingCat.{w+1}}
    (φ : A ⟶ B) (ψ : A' ⟶ B') (g : RingedToposMorphism B B')
    {M X H : SheafOfModules.{w+1} (ringCatSheaf B)}
    {M' X' H' : SheafOfModules.{w+1} (ringCatSheaf B')}
    (i : cotangentKernelInQuotientRing φ ≅ M)
    (i' : cotangentKernelInQuotientRing ψ ≅ M')
    (k : (modulePullback B B' g).obj M ⟶ M') (x : (modulePullback B B' g).obj X ⟶ X')
    (j : M ⟶ H) (j' : M' ⟶ H') (l : X ⟶ H) (l' : X' ⟶ H') :
    letI : (PresheafOfModules.pushforward.{w+1} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w+1} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let ηφ := (SheafOfModules.pullbackPushforwardAdjunction.{w+1} (F := 𝟭 C)
        (RingMap J φ B)).unit.app (cotangentKernelInSourceRing φ)
    letI : (PresheafOfModules.pushforward.{w+1} (F := 𝟭 D) (RingMap K ψ B').hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w+1} (F := 𝟭 D) (RingMap K ψ B')).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let ηψ := (SheafOfModules.pullbackPushforwardAdjunction.{w+1} (F := 𝟭 D)
        (RingMap K ψ B')).unit.app (cotangentKernelInSourceRing ψ)
    let b := fun (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)) =>
      i.hom.val.app (op V) (ηφ.val.app (op V) s)
    let b' := fun (V : D) (s : (cotangentKernelInSourceRing ψ).val.obj (op V)) =>
      i'.hom.val.app (op V) (ηψ.val.app (op V) s)
    ∀ (ξ : ∀ V : C, (cotangentKernelInSourceRing φ).val.obj (op V) → X.val.obj (op V))
      (ξ' : ∀ V : D, (cotangentKernelInSourceRing ψ).val.obj (op V) → X'.val.obj (op V)),
    (∀ V s, j.val.app (op V) (b V s) = l.val.app (op V) (ξ V s)) →
    (∀ V s, j'.val.app (op V) (b' V s) = l'.val.app (op V) (ξ' V s)) →

    (∀ (V : C) (U : D)
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type (w+1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
      ∃ s', k.val.app (op U) (modulePullbackPointValue g M p (b V s)) = b' U s' ∧
        x.val.app (op U) (modulePullbackPointValue g X p (ξ V s)) = ξ' U s') →
    ∀ t : (modulePullback B B' g).obj H ⟶ H',
      (modulePullback B B' g).map l ≫ t = x ≫ l' →
      (modulePullback B B' g).map j ≫ t = k ≫ j' := by
  intro ηφ ηψ b b' ξ ξ' hj hj' hk t ht
  apply ((modulePullbackDirectImageAdjunction B B' g).homEquiv M H').injective
  refine conormalKernelGenerators_ext φ i _ _ ?_
  intro V s
  apply evaluateDirectImageSection_ext (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
    sheafCompose K (forget AddCommGrpCat.{w+1})).obj H') g.geometric
  intro U p
  rw [evaluateDirectImageSection_homEquiv, evaluateDirectImageSection_homEquiv]
  obtain ⟨s', hs, hx⟩ := hk V U p s
  have e := congrArg (fun f => (f.val.app (op U)).hom (modulePullbackPointValue g X p (ξ V s))) ht
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply, modulePullbackPointValue_naturality] at e ⊢
  rw [hj, hs, hj', ← hx]
  exact e
end HodgeAtoms.Stack.CotangentLocal
