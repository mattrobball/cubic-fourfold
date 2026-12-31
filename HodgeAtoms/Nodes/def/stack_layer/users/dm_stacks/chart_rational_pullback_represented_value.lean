module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.RingTheory.TensorProduct.Nontrivial
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import Mathlib.Data.Int.Interval

/-!
# The value of the generic chart map on a represented function

Step of `chartRationalPullback_existsUnique`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `ρ`, `pW`, `e` be as produced by `chartRationalPullback_genericMap`: `e` is a dominant map
from `Spec Frac(O_{U,u})` to the selected dense affine open, compatible with the chart through the
coarse map, and `ρ` is `e` on global functions. Then `ρ` has the rational-representative property:
if `f` is represented by `g : V ⟶ 𝔸¹_B` on a dense open substack, and `a = g|_O · b` on `Ω ∩ O` with
`b_u ≠ 0`, then `ρ f · b_u = a_u` in `Frac(O_{U,u})`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_rational_pullback_represented_value"]
theorem chartRationalPullback_representedValue {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    let A := U.presheaf.stalk u
    let A1 : StackOver B :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (𝔸(PUnit.{u + 1}; B) ↘ B)))
    let coord : Γ(𝔸(PUnit.{u + 1}; B), ⊤) := AffineSpace.coord B PUnit.unit
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    ∀ (ρ : AS.2.2.1.functionField →+* FractionRing A)
      (pW : StackInGroupoids.Hom (schemeStack U) N.sourceWhole.W.toStack)
      (e : Spec (.of (FractionRing A)) ⟶ AS.2.2.1),
      IsDominant e →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (pW.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) p) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
            U.fromSpecStalk u))).vcomp (pW.vcomp AS.2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map e ≫ AS.2.2.2.1))) →
      (∀ r : Γ(AS.2.2.1, ⊤), ρ (AS.2.2.1.germToFunctionField ⊤ r) =
        (Scheme.ΓSpecIso (.of (FractionRing A))).hom (e.appTop r)) →
      ∀ (f : AS.2.2.1.functionField) (V : StackOver B) (jV : StackOver.Hom V N.source)
        (_hjV : dmStackOpenImmersion N.source V jV)
        (fV : dmFiniteTypeProperStacks.points V.X → dmFiniteTypeProperStacks.points N.source.X)
        (_hfV : (letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
            dmFiniteTypeProperStacks.pointsTopology V.X
          Continuous fV) ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (s : T),
            fV (dmFiniteTypeProperStacks.pointOfScheme V.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme N.source.X T (t.vcomp jV.left) s) ∧
          DenseRange fV)
        (g : StackOver.Hom V A1),
        (∃ (T : Scheme.{u}) (i : T ⟶ AS.2.2.1) (_hT : AlgebraicGeometry.IsIntegral T)
          (_hiDom : IsDominant i)
          (tV : StackInGroupoids.Hom (schemeStack T) V.X)
          (tS : StackInGroupoids.Hom (schemeStack T) N.sourceWhole.W.toStack)
          (γ : T ⟶ 𝔸(PUnit.{u + 1}; B)),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (tS.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
            (tV.vcomp jV.left)) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification (tS.vcomp AS.2.1.left)
            (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map i ≫ AS.2.2.2.1))) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification (tV.vcomp g.left)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map γ))) ∧
          ∃ (_ : Nonempty T),
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) f = T.germToFunctionField ⊤ (γ.appTop coord)) →
        ∀ (O : U.Opens)
          (_hO : (O : Set U) = {x | ∃ v, fV v =
            dmFiniteTypeProperStacks.pointOfScheme N.source.X U p x})
          (tO : StackInGroupoids.Hom (schemeStack O.toScheme) V.X)
          (γO : O.toScheme ⟶ 𝔸(PUnit.{u + 1}; B)),
          Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp jV.left)
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp
              p)) →
          Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp g.left)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map γO))) →
          ∀ (Ω : U.Opens) (_hΩaff : IsAffineOpen Ω) (_hΩint : AlgebraicGeometry.IsIntegral Ω.toScheme)
            (hu : u ∈ Ω) (a b : Γ(U, Ω)),
            U.presheaf.germ Ω u hu b ≠ 0 →
            U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op a =
              U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op b *
                U.presheaf.map (homOfLE inf_le_right : Ω ⊓ O ⟶ O).op
                  (O.topIso.hom (γO.appTop coord)) →
            ρ f * algebraMap A (FractionRing A) (U.presheaf.germ Ω u hu b) =
              algebraMap A (FractionRing A) (U.presheaf.germ Ω u hu a) := by
  classical
  dsimp only
  set AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
  have : IsAffine AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
  have : Nonempty AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
  have : AlgebraicGeometry.IsIntegral AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  set A := U.presheaf.stalk u
  have : IsNormalScheme U := N.normal U p _hEt _hSurj
  have : IsDomain A := IsNormalScheme.isDomain_stalk u
  intro ρ pW e heDom hLift hCompat hρ f V jV hjV fV hfV g hRep O hO tO γO htO_jV htO_g
    Ω hΩaff hΩint hu a b hb hab
  rcases hRep with ⟨T, i, hT, hiDom, tV, tS, γ, hTS_V, hTS_M, hTV_g, hTne, hfT⟩
  -- Helper: `(Scheme.ΓSpecIso _).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso _).hom = φ`.
  have hSpec_appTop : ∀ {R S : CommRingCat.{u}} (φ : R ⟶ S),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom = φ := by
    intro R S φ
    have hnat := Scheme.ΓSpecIso_inv_naturality φ
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Step 1: `Ω ⊓ O` is nonempty (because `p` is a smooth atlas so its point map is open,
  -- hence the image of `Ω` meets the dense range of `fV`).
  have hΩO_nonempty : ((Ω ⊓ O : U.Opens) : Set U).Nonempty := by
    have hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
      refine ⟨_hEt.1, _hEt.2.1, fun Z t => ?_⟩
      obtain ⟨R, π, hπ⟩ := _hEt.2.2 Z t
      exact ⟨R, π, inferInstance⟩
    let atlas : SmoothAtlas N.source.X.toSchPseudofunctor :=
      ⟨U, p, hSmooth, _hSurj⟩
    have hOpen : @IsOpenMap U (dmFiniteTypeProperStacks.points N.source.X) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology N.source.X)
        (dmFiniteTypeProperStacks.pointOfScheme N.source.X U p) :=
      (points_atlas_and_space_agreement.2 atlas).2.1
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    have hImgOpen : IsOpen (dmFiniteTypeProperStacks.pointOfScheme N.source.X U p '' (Ω : Set U)) :=
      hOpen Ω Ω.isOpen
    have hImgNe : (dmFiniteTypeProperStacks.pointOfScheme N.source.X U p '' (Ω : Set U)).Nonempty :=
      ⟨_, u, hu, rfl⟩
    obtain ⟨_, ⟨x, hxΩ, rfl⟩, ⟨v, hv⟩⟩ := hfV.2.2.inter_open_nonempty _ hImgOpen hImgNe
    have hxO : x ∈ (O : Set U) := by
      rw [hO]
      exact ⟨v, hv⟩
    exact ⟨x, hxΩ, hxO⟩
  -- Step 2: `η : Spec (FractionRing A) ⟶ U` factors through `Ω ⊓ O` and hence through `O`.
  let η : Spec (.of (FractionRing A)) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ U.fromSpecStalk u
  have hFromStalk_mem : ∀ (W : U.Opens) (_ : u ∈ W), ⊤ ≤ (U.fromSpecStalk u) ⁻¹ᵁ W := by
    intro W huW x _
    have hspec : (U.fromSpecStalk u).base x ⤳ u := by
      have hmem : (U.fromSpecStalk u).base x ∈ Set.range (U.fromSpecStalk u) := ⟨x, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at hmem
    exact hspec.mem_open W.isOpen huW
  have hη_appLE : ∀ (W : U.Opens) (huW : u ∈ W) (hle : ⊤ ≤ η ⁻¹ᵁ W) (s : Γ(U, W)),
      (Scheme.ΓSpecIso (.of (FractionRing A))).hom (η.appLE W ⊤ hle s) =
        algebraMap A (FractionRing A) (U.presheaf.germ W u huW s) := by
    intro W huW hle s
    have hleA : ⊤ ≤ (U.fromSpecStalk u) ⁻¹ᵁ W := hFromStalk_mem W huW
    have hcomp : η.appLE W ⊤ hle =
        (U.fromSpecStalk u).appLE W ⊤ hleA ≫
          (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))).appTop := by
      change (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫
          U.fromSpecStalk u).appLE W ⊤ hle = _
      exact (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))))
        (U.fromSpecStalk u) W ⊤ ⊤ hleA le_top).symm
    have hstalk : (U.fromSpecStalk u).appLE W ⊤ hleA =
        U.presheaf.germ W u huW ≫ (Scheme.ΓSpecIso A).inv := by
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app huW, Category.assoc, Category.assoc,
        ← CategoryTheory.Functor.map_comp]
      have hid : (homOfLE le_top : (U.fromSpecStalk u) ⁻¹ᵁ W ⟶ ⊤).op ≫
          (homOfLE hleA : ⊤ ⟶ (U.fromSpecStalk u) ⁻¹ᵁ W).op = 𝟙 (op ⊤) := rfl
      rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]
    have hmap : η.appLE W ⊤ hle ≫ (Scheme.ΓSpecIso (.of (FractionRing A))).hom =
        U.presheaf.germ W u huW ≫ CommRingCat.ofHom (algebraMap A (FractionRing A)) := by
      rw [hcomp, hstalk, Category.assoc, Category.assoc]
      exact congrArg (U.presheaf.germ W u huW ≫ ·)
        (hSpec_appTop (R := A) (S := .of (FractionRing A))
          (CommRingCat.ofHom (algebraMap A (FractionRing A))))
    exact ConcreteCategory.congr_hom hmap s
  have hLift_appTop : ∀ {W : U.Opens} {g : Spec (.of (FractionRing A)) ⟶ W.toScheme}
      (hg : g ≫ W.ι = η) (hle : ⊤ ≤ η ⁻¹ᵁ W) (r : Γ(W.toScheme, ⊤)),
      g.appTop r = η.appLE W ⊤ hle (W.topIso.hom r) := by
    intro W g hg hle r
    have hle' : ⊤ ≤ (g ≫ W.ι) ⁻¹ᵁ W := by rwa [hg]
    have hleW : ⊤ ≤ W.ι ⁻¹ᵁ W := fun y _ => y.2
    have h1 : W.ι.appLE W ⊤ hleW ≫ g.appTop = (g ≫ W.ι).appLE W ⊤ hle' :=
      Scheme.Hom.appLE_comp_appLE g W.ι W ⊤ ⊤ hleW le_top
    have h2 : (g ≫ W.ι).appLE W ⊤ hle' = η.appLE W ⊤ hle := by
      generalize hη' : η = η' at hg hle ⊢
      subst hg
      rfl
    have h3 : W.ι.appLE W ⊤ hleW = W.topIso.inv := by
      rw [Scheme.Opens.ι_appLE]
      rfl
    have h4 : W.topIso.inv ≫ g.appTop = η.appLE W ⊤ hle := h3 ▸ h1.trans h2
    have h5 := ConcreteCategory.congr_hom h4 (W.topIso.hom r)
    have hinv : W.topIso.inv (W.topIso.hom r) = r := ConcreteCategory.congr_hom W.topIso.hom_inv_id r
    change g.appTop (W.topIso.inv (W.topIso.hom r)) = η.appLE W ⊤ hle (W.topIso.hom r) at h5
    rw [hinv] at h5
    exact h5
  have hη_mem_Ω : Set.range η.base ⊆ Set.range Ω.ι.base := by
    rintro _ ⟨x, rfl⟩
    have hyΩ : η.base x ∈ (Ω : Set U) :=
      hFromStalk_mem Ω hu (x := (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))).base x) trivial
    simpa [Scheme.Opens.range_ι] using hyΩ
  let ηΩ : Spec (.of (FractionRing A)) ⟶ Ω.toScheme := IsOpenImmersion.lift Ω.ι η hη_mem_Ω
  have hηΩ_fac : ηΩ ≫ Ω.ι = η := IsOpenImmersion.lift_fac Ω.ι η hη_mem_Ω
  have hη_app_Ω : ∀ r : Γ(Ω.toScheme, ⊤),
      (Scheme.ΓSpecIso (.of (FractionRing A))).hom (ηΩ.appTop r) =
        algebraMap A (FractionRing A) (U.presheaf.germ Ω u hu (Ω.topIso.hom r)) := by
    intro r
    have hle : ⊤ ≤ η ⁻¹ᵁ Ω := fun x _ => by
      have hx := hη_mem_Ω ⟨x, rfl⟩
      simpa [Scheme.Opens.range_ι] using hx
    rw [hLift_appTop hηΩ_fac hle r, hη_appLE Ω hu hle]
  have hη_mem_ΩO : Set.range η.base ⊆ Set.range (Ω ⊓ O).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨x₀, hx₀Ω, hx₀O⟩ := hΩO_nonempty
    have : IsAffine Ω.toScheme := hΩaff
    have hW'_open : IsOpen (Ω.ι.base ⁻¹' ((Ω ⊓ O : U.Opens) : Set U)) :=
      (Ω ⊓ O).isOpen.preimage Ω.ι.continuous
    have hzW' : (⟨x₀, hx₀Ω⟩ : Ω.toScheme) ∈ Ω.ι.base ⁻¹' ((Ω ⊓ O : U.Opens) : Set U) :=
      ⟨hx₀Ω, hx₀O⟩
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hzr, hrsub⟩ :=
      (isBasis_basicOpen Ω.toScheme).exists_subset_of_mem_open hzW' hW'_open
    have hr0 : r ≠ 0 := by
      intro h0
      subst h0
      simp at hzr
      exact hzr
    have hgerm_ne : U.presheaf.germ Ω u hu (Ω.topIso.hom r) ≠ 0 := by
      intro h0
      have htop_ne : Ω.toScheme.presheaf.germ ⊤ ⟨u, hu⟩ trivial r ≠ 0 := by
        intro h1
        exact hr0 (germ_injective_of_isIntegral (X := Ω.toScheme) (U := ⊤) ⟨u, hu⟩ trivial
          (by simpa using h1))
      have hleΩ : ⊤ ≤ Ω.ι ⁻¹ᵁ Ω := fun y _ => y.2
      have htopInv : Ω.ι.appLE Ω ⊤ hleΩ = Ω.topIso.inv := by
        rw [Scheme.Opens.ι_appLE]
        rfl
      have hcomm' : Ω.topIso.inv ≫ Ω.toScheme.presheaf.germ ⊤ ⟨u, hu⟩ trivial =
          U.presheaf.germ Ω u hu ≫ Ω.ι.stalkMap ⟨u, hu⟩ := by
        rw [← htopInv, Scheme.Hom.appLE, Category.assoc,
          TopCat.Presheaf.germ_res Ω.toScheme.presheaf (homOfLE hleΩ) ⟨u, hu⟩ trivial]
        exact (Scheme.Hom.germ_stalkMap Ω.ι Ω ⟨u, hu⟩ hu).symm
      have hzero : Ω.toScheme.presheaf.germ ⊤ ⟨u, hu⟩ trivial r = 0 := by
        have hstep := ConcreteCategory.congr_hom hcomm' (Ω.topIso.hom r)
        have hinv : Ω.topIso.inv (Ω.topIso.hom r) = r :=
          ConcreteCategory.congr_hom Ω.topIso.hom_inv_id r
        change Ω.toScheme.presheaf.germ ⊤ ⟨u, hu⟩ trivial (Ω.topIso.inv (Ω.topIso.hom r)) =
          (Ω.ι.stalkMap ⟨u, hu⟩).hom (U.presheaf.germ Ω u hu (Ω.topIso.hom r)) at hstep
        rw [hinv, h0] at hstep
        exact hstep.trans (map_zero ((Ω.ι.stalkMap ⟨u, hu⟩).hom))
      exact htop_ne hzero
    have hval_ne : (Scheme.ΓSpecIso (.of (FractionRing A))).hom (ηΩ.appTop r) ≠ 0 := by
      rw [hη_app_Ω r]
      exact (map_ne_zero_iff (algebraMap A (FractionRing A))
        (IsFractionRing.injective A (FractionRing A))).2 hgerm_ne
    have hunit : IsUnit (ηΩ.appTop r) := by
      have hu' : IsUnit ((Scheme.ΓSpecIso (.of (FractionRing A))).hom (ηΩ.appTop r)) :=
        isUnit_iff_ne_zero.2 hval_ne
      have hmap := RingHom.isUnit_map (Scheme.ΓSpecIso (.of (FractionRing A))).inv.hom hu'
      have hinv : (Scheme.ΓSpecIso (.of (FractionRing A))).inv.hom
          ((Scheme.ΓSpecIso (.of (FractionRing A))).hom (ηΩ.appTop r)) = ηΩ.appTop r :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (FractionRing A))).hom_inv_id (ηΩ.appTop r)
      rwa [hinv] at hmap
    have hx_basic : x ∈ (Spec (.of (FractionRing A))).basicOpen (ηΩ.appTop r) :=
      (Scheme.mem_basicOpen_top _ _ _).2 (RingHom.isUnit_map _ hunit)
    have hηΩx : ηΩ.base x ∈ Ω.toScheme.basicOpen r := by
      have hpre := Scheme.preimage_basicOpen ηΩ r
      exact (Set.ext_iff.1 (congrArg SetLike.coe hpre) x).2 hx_basic
    have hmem : ηΩ.base x ∈ Ω.ι.base ⁻¹' ((Ω ⊓ O : U.Opens) : Set U) := hrsub hηΩx
    have heq : Ω.ι.base (ηΩ.base x) = η.base x := by
      change (ηΩ ≫ Ω.ι).base x = η.base x
      rw [hηΩ_fac]
    rwa [← heq]
  let ηΩO : Spec (.of (FractionRing A)) ⟶ (Ω ⊓ O).toScheme :=
    IsOpenImmersion.lift (Ω ⊓ O).ι η hη_mem_ΩO
  have hηΩO_fac : ηΩO ≫ (Ω ⊓ O).ι = η := IsOpenImmersion.lift_fac (Ω ⊓ O).ι η hη_mem_ΩO
  let ηO : Spec (.of (FractionRing A)) ⟶ O.toScheme := ηΩO ≫ U.homOfLE inf_le_right
  have hηO : ηO ≫ O.ι = η := by
    dsimp [ηO]
    rw [Category.assoc, Scheme.homOfLE_ι, hηΩO_fac]
  -- Step 3: Pull back `hab` along `η` to reduce to `ρ f = (ηO ≫ γO).appTop coord`.
  have hPull :
      algebraMap A (FractionRing A) (U.presheaf.germ Ω u hu a) =
        algebraMap A (FractionRing A) (U.presheaf.germ Ω u hu b) *
          (Scheme.ΓSpecIso (.of (FractionRing A))).hom
            ((ηO ≫ γO).appTop (AffineSpace.coord B PUnit.unit)) := by
    have hleΩO : ⊤ ≤ η ⁻¹ᵁ (Ω ⊓ O) := fun x _ => by
      have hx := hη_mem_ΩO ⟨x, rfl⟩
      simpa [Scheme.Opens.range_ι] using hx
    have hleΩ : ⊤ ≤ η ⁻¹ᵁ Ω := le_trans hleΩO (OrderHom.monotone _ inf_le_left)
    have hleO : ⊤ ≤ η ⁻¹ᵁ O := le_trans hleΩO (OrderHom.monotone _ inf_le_right)
    have hmap_ab := congrArg (fun z =>
      (Scheme.ΓSpecIso (.of (FractionRing A))).hom (η.appLE (Ω ⊓ O) ⊤ hleΩO z)) hab
    rw [map_mul, map_mul] at hmap_ab
    have hresL : ∀ s : Γ(U, Ω),
        η.appLE (Ω ⊓ O) ⊤ hleΩO (U.presheaf.map (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op s) =
          η.appLE Ω ⊤ hleΩ s := fun s =>
      ConcreteCategory.congr_hom (Scheme.Hom.map_appLE η hleΩO (homOfLE inf_le_left : Ω ⊓ O ⟶ Ω).op) s
    have hresR : ∀ s : Γ(U, O),
        η.appLE (Ω ⊓ O) ⊤ hleΩO (U.presheaf.map (homOfLE inf_le_right : Ω ⊓ O ⟶ O).op s) =
          η.appLE O ⊤ hleO s := fun s =>
      ConcreteCategory.congr_hom (Scheme.Hom.map_appLE η hleΩO (homOfLE inf_le_right : Ω ⊓ O ⟶ O).op) s
    rw [hresL a, hresL b, hresR, hη_appLE Ω hu hleΩ a, hη_appLE Ω hu hleΩ b] at hmap_ab
    have hηO_app : η.appLE O ⊤ hleO (O.topIso.hom (γO.appTop (AffineSpace.coord B PUnit.unit))) =
        (ηO ≫ γO).appTop (AffineSpace.coord B PUnit.unit) := by
      rw [← hLift_appTop hηO hleO (γO.appTop (AffineSpace.coord B PUnit.unit))]
      rfl
    rw [hηO_app] at hmap_ab
    exact hmap_ab
  suffices hval :
      ρ f = (Scheme.ΓSpecIso (.of (FractionRing A))).hom
        ((ηO ≫ γO).appTop (AffineSpace.coord B PUnit.unit)) by
    rw [hval, mul_comm, ← hPull]
  -- Step 4: Factor `e` and `ξ_T ≫ i` through `V_S.fromSpecStalk (genericPoint V_S)`.
  let ρHom : AS.2.2.1.functionField ⟶ CommRingCat.of (FractionRing A) := CommRingCat.ofHom ρ
  have he_factor :
      e = Spec.map ρHom ≫ AS.2.2.1.fromSpecStalk (genericPoint AS.2.2.1) := by
    rw [← cancel_mono AS.2.2.1.toSpecΓ, Scheme.toSpecΓ_naturality e, Scheme.toSpecΓ_naturality]
    congr 2
    rw [← cancel_mono (Scheme.ΓSpecIso (.of (FractionRing A))).hom]
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.fromSpecStalk_appTop, Category.assoc,
      Category.assoc]
    have htop_id : (Spec AS.2.2.1.functionField).presheaf.map (homOfLE le_top).op = 𝟙 _ :=
      (Spec AS.2.2.1.functionField).presheaf.map_id _
    rw [htop_id, Category.id_comp]
    have hspec : (Scheme.ΓSpecIso AS.2.2.1.functionField).inv ≫ (Spec.map ρHom).appTop ≫
        (Scheme.ΓSpecIso (.of (FractionRing A))).hom = ρHom :=
      hSpec_appTop (R := AS.2.2.1.functionField) (S := .of (FractionRing A)) ρHom
    change e.appTop ≫ (Scheme.ΓSpecIso (.of (FractionRing A))).hom =
      AS.2.2.1.germToFunctionField ⊤ ≫
        ((Scheme.ΓSpecIso AS.2.2.1.functionField).inv ≫ (Spec.map ρHom).appTop ≫
          (Scheme.ΓSpecIso (.of (FractionRing A))).hom)
    rw [hspec]
    ext r
    exact (hρ r).symm
  have hi_factor :
      T.fromSpecStalk (genericPoint T) ≫ i =
        Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) ≫ AS.2.2.1.fromSpecStalk (genericPoint AS.2.2.1) :=
    ((i.eq_functionFieldMap_iff (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)).mp rfl).symm
  -- Step 5: Construct an algebraically closed field `F : Type u` over `V_S.functionField`
  -- extending both `FractionRing A` (via `ρ`) and `T.functionField` (via `i.functionFieldMap`).
  obtain ⟨F, _, _, φ₁, φ₂, hφ⟩ :
      ∃ (F : Type u) (_ : Field F) (_ : IsAlgClosed F)
        (φ₁ : CommRingCat.of (FractionRing A) ⟶ CommRingCat.of F)
        (φ₂ : T.functionField ⟶ CommRingCat.of F),
        ρHom ≫ φ₁ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) ≫ φ₂ := by
    let _ : Algebra AS.2.2.1.functionField (FractionRing A) := ρ.toAlgebra
    let _ : Algebra AS.2.2.1.functionField T.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom.toAlgebra
    let R := TensorProduct AS.2.2.1.functionField (FractionRing A) T.functionField
    have : Nontrivial R :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
        AS.2.2.1.functionField (FractionRing A) T.functionField
        (RingHom.injective ρ) (RingHom.injective (AlgebraicGeometry.Scheme.Hom.functionFieldMap i).hom)
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    let F := AlgebraicClosure (R ⧸ m)
    let q : R →+* F := (algebraMap (R ⧸ m) F).comp (Ideal.Quotient.mk m)
    let incL : FractionRing A →+* R :=
      (Algebra.TensorProduct.includeLeft (R := AS.2.2.1.functionField)
        (S := AS.2.2.1.functionField) (A := FractionRing A) (B := T.functionField)).toRingHom
    let incR : T.functionField →+* R :=
      (Algebra.TensorProduct.includeRight (R := AS.2.2.1.functionField)
        (A := FractionRing A) (B := T.functionField)).toRingHom
    let φ₁ : CommRingCat.of (FractionRing A) ⟶ CommRingCat.of F :=
      CommRingCat.ofHom (q.comp incL)
    let φ₂ : T.functionField ⟶ CommRingCat.of F :=
      CommRingCat.ofHom (q.comp incR)
    refine ⟨F, inferInstance, inferInstance, φ₁, φ₂, ?_⟩
    ext x
    change q ((ρ x) ⊗ₜ[AS.2.2.1.functionField] (1 : T.functionField)) =
      q ((1 : FractionRing A) ⊗ₜ[AS.2.2.1.functionField] (AlgebraicGeometry.Scheme.Hom.functionFieldMap i x))
    have h1 : x • (1 : FractionRing A) = ρ x := by
      rw [Algebra.smul_def, mul_one]; rfl
    have h2 : x • (1 : T.functionField) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) x := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [← h1, ← h2, TensorProduct.smul_tmul]
  -- Step 6: Geometric point chase over `Spec F` through `M`, `S'`, `S`, `V`, `𝔸¹_B`.
  let K : Scheme.{u} := Spec (.of F)
  let s₁ : K ⟶ Spec (.of (FractionRing A)) := Spec.map φ₁
  let s₂ : K ⟶ Spec T.functionField := Spec.map φ₂
  have hγ_eq : s₁ ≫ ηO ≫ γO = s₂ ≫ T.fromSpecStalk (genericPoint T) ≫ γ := by
    let αU : K ⟶ U := s₁ ≫ η
    let αO : K ⟶ O.toScheme := s₁ ≫ ηO
    have hαO : αO ≫ O.ι = αU := by
      dsimp only [αO, αU]
      rw [Category.assoc, hηO]
    let αT : K ⟶ T := s₂ ≫ T.fromSpecStalk (genericPoint T)
    have hs_e : s₁ ≫ e = αT ≫ i := by
      rw [he_factor, ← Category.assoc]
      dsimp only [s₁, αT]
      rw [← Spec.map_comp, Category.assoc, hi_factor, ← Category.assoc]
      dsimp only [s₂]
      rw [← Spec.map_comp]
      exact congrArg (· ≫ AS.2.2.1.fromSpecStalk (genericPoint AS.2.2.1))
        (congrArg Spec.map hφ)
    let hMap {S₁ S₂ : Scheme.{u}} (m : S₁ ⟶ S₂) :
        StackInGroupoids.Hom (schemeStack S₁) (schemeStack S₂) :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map m)
    let mk {S : Scheme.{u}} (m : K ⟶ S) : (schemeStack S).toSchPseudofunctor.obj ⟨op K⟩ :=
      show ULift.{u + 1} (Discrete (K ⟶ S)) from ⟨⟨m⟩⟩
    let idK : (schemeStack K).toSchPseudofunctor.obj ⟨op K⟩ := mk (𝟙 K)
    let q₁ : StackInGroupoids.Hom (schemeStack K) N.sourceWhole.W.toStack :=
      (hMap αU).vcomp pW
    let q₂ : StackInGroupoids.Hom (schemeStack K) N.sourceWhole.W.toStack :=
      (hMap αT).vcomp tS
    -- Show `q₁` and `q₂` have the same image in `M(K)`.
    rcases hCompat with ⟨mCompat⟩
    rcases hTS_M with ⟨mTS_M⟩
    have hM₁ :
        pt AS.1.left.obj ((AS.2.1.left.app ⟨op K⟩).toFunctor.obj
            ((q₁.app ⟨op K⟩).toFunctor.obj idK)) =
          AS.2.2.2.1.app (op K) (s₁ ≫ e) := by
      have hid : ((hMap αU).app ⟨op K⟩).toFunctor.obj idK = mk αU := by
        change ULift.up (Discrete.mk (𝟙 K ≫ αU)) = ULift.up (Discrete.mk αU)
        rw [Category.id_comp]
      have h1 := hom_eq AS.1.left.obj ((mCompat.app ⟨op K⟩).toNatTrans.app (mk s₁))
      have hobj : ((q₁.app ⟨op K⟩).toFunctor.obj idK) =
          (pW.app ⟨op K⟩).toFunctor.obj (mk αU) := by
        change (pW.app ⟨op K⟩).toFunctor.obj (((hMap αU).app ⟨op K⟩).toFunctor.obj idK) = _
        rw [hid]
      rw [hobj]
      exact h1
    have hM₂ :
        pt AS.1.left.obj ((AS.2.1.left.app ⟨op K⟩).toFunctor.obj
            ((q₂.app ⟨op K⟩).toFunctor.obj idK)) =
          AS.2.2.2.1.app (op K) (αT ≫ i) := by
      have hid : ((hMap αT).app ⟨op K⟩).toFunctor.obj idK = mk αT := by
        change ULift.up (Discrete.mk (𝟙 K ≫ αT)) = ULift.up (Discrete.mk αT)
        rw [Category.id_comp]
      have h2 := hom_eq AS.1.left.obj ((mTS_M.app ⟨op K⟩).toNatTrans.app (mk αT))
      have hobj : ((q₂.app ⟨op K⟩).toFunctor.obj idK) =
          (tS.app ⟨op K⟩).toFunctor.obj (mk αT) := by
        change (tS.app ⟨op K⟩).toFunctor.obj (((hMap αT).app ⟨op K⟩).toFunctor.obj idK) = _
        rw [hid]
      rw [hobj]
      exact h2
    have hMeq :
        pt AS.1.left.obj ((AS.2.1.left.app ⟨op K⟩).toFunctor.obj
            ((q₁.app ⟨op K⟩).toFunctor.obj idK)) =
          pt AS.1.left.obj ((AS.2.1.left.app ⟨op K⟩).toFunctor.obj
            ((q₂.app ⟨op K⟩).toFunctor.obj idK)) := by
      rw [hM₁, hM₂, hs_e]
    -- Apply coarse moduli space bijection on `F`-points of `S'`.
    obtain ⟨isoObj⟩ := AS.2.2.2.2.2.2.2.1.2.nonempty_iso_obj F hMeq
    -- Obtain an isomorphism between `v₁` and `v₂` in `N.source.X(K)` after applying `jV.left`.
    have : IsGroupoid (N.source.X.toSchPseudofunctor.obj ⟨op K⟩) := _hEt.2.1 K
    let v₁ := (tO.app ⟨op K⟩).toFunctor.obj (mk αO)
    let v₂ := (tV.app ⟨op K⟩).toFunctor.obj (mk αT)
    let incl := (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
    have hIsoS : Nonempty ((jV.left.app ⟨op K⟩).toFunctor.obj v₁ ≅
        (jV.left.app ⟨op K⟩).toFunctor.obj v₂) := by
      rcases hLift with ⟨mLift⟩
      rcases htO_jV with ⟨mO_jV⟩
      rcases hTS_V with ⟨mTS_V⟩
      have hidU : ((hMap αU).app ⟨op K⟩).toFunctor.obj idK = mk αU := by
        change ULift.up (Discrete.mk (𝟙 K ≫ αU)) = ULift.up (Discrete.mk αU)
        rw [Category.id_comp]
      have hidT : ((hMap αT).app ⟨op K⟩).toFunctor.obj idK = mk αT := by
        change ULift.up (Discrete.mk (𝟙 K ≫ αT)) = ULift.up (Discrete.mk αT)
        rw [Category.id_comp]
      -- `jV v₁ ⟶ p(αO ≫ O.ι) = p(αU)`
      let e1 : (jV.left.app ⟨op K⟩).toFunctor.obj v₁ ≅ (p.app ⟨op K⟩).toFunctor.obj (mk αU) :=
        @asIso _ _ _ _ ((mO_jV.app ⟨op K⟩).toNatTrans.app (mk αO)) (IsGroupoid.all_isIso _) ≪≫
          eqToIso (by
            change (p.app ⟨op K⟩).toFunctor.obj (mk (αO ≫ O.ι)) = _
            rw [hαO])
      -- `incl(pW(αU)) ⟶ p(αU)`
      let e2 : (incl.app ⟨op K⟩).toFunctor.obj ((pW.app ⟨op K⟩).toFunctor.obj (mk αU)) ≅
          (p.app ⟨op K⟩).toFunctor.obj (mk αU) :=
        @asIso _ _ _ _ ((mLift.app ⟨op K⟩).toNatTrans.app (mk αU)) (IsGroupoid.all_isIso _)
      -- `incl(q₁(idK)) ⟶ incl(q₂(idK))`
      let e3 : (incl.app ⟨op K⟩).toFunctor.obj ((pW.app ⟨op K⟩).toFunctor.obj (mk αU)) ≅
          (incl.app ⟨op K⟩).toFunctor.obj ((tS.app ⟨op K⟩).toFunctor.obj (mk αT)) :=
        eqToIso (by
          change (incl.app ⟨op K⟩).toFunctor.obj ((pW.app ⟨op K⟩).toFunctor.obj (mk αU)) =
            (incl.app ⟨op K⟩).toFunctor.obj
              ((pW.app ⟨op K⟩).toFunctor.obj (((hMap αU).app ⟨op K⟩).toFunctor.obj idK))
          rw [hidU]) ≪≫
        (incl.app ⟨op K⟩).toFunctor.mapIso isoObj ≪≫
        eqToIso (by
          change (incl.app ⟨op K⟩).toFunctor.obj
            ((tS.app ⟨op K⟩).toFunctor.obj (((hMap αT).app ⟨op K⟩).toFunctor.obj idK)) = _
          rw [hidT])
      -- `incl(tS(αT)) ⟶ jV(v₂)`
      let e4 : (incl.app ⟨op K⟩).toFunctor.obj ((tS.app ⟨op K⟩).toFunctor.obj (mk αT)) ≅
          (jV.left.app ⟨op K⟩).toFunctor.obj v₂ :=
        @asIso _ _ _ _ ((mTS_V.app ⟨op K⟩).toNatTrans.app (mk αT)) (IsGroupoid.all_isIso _)
      exact ⟨e1 ≪≫ e2.symm ≪≫ e3 ≪≫ e4⟩
    rcases hIsoS with ⟨isoS⟩
    -- Use `representableOpenImmersion` for `jV` to lift `isoS` to an isomorphism `v₁ ≅ v₂` in `V.X(K)`.
    let tK : StackInGroupoids.Hom (schemeStack K) N.source.X :=
      ((hMap αT).vcomp tV).vcomp jV.left
    obtain ⟨R, Wopen, eW, hOpenW⟩ := hjV.2.2.2.2.2.2.2.2 K tK
    have : IsOpenImmersion (yoneda.preimage (eW.inv ≫ R.toBase)) := hOpenW
    have hEquiv := R.isEquivalence (op K)
    let E := (R.equiv (op K)).asEquivalence
    have htK_eq : (tK.app ⟨op K⟩).toFunctor.obj idK = (jV.left.app ⟨op K⟩).toFunctor.obj v₂ := by
      have hidT : ((hMap αT).app ⟨op K⟩).toFunctor.obj idK = mk αT := by
        change ULift.up (Discrete.mk (𝟙 K ≫ αT)) = ULift.up (Discrete.mk αT)
        rw [Category.id_comp]
      change (jV.left.app ⟨op K⟩).toFunctor.obj
        ((tV.app ⟨op K⟩).toFunctor.obj (((hMap αT).app ⟨op K⟩).toFunctor.obj idK)) = _
      rw [hidT]
    let c₁ : Limits.CategoricalPullback (jV.left.app ⟨op K⟩).toFunctor (tK.app ⟨op K⟩).toFunctor :=
      ⟨v₁, idK, isoS ≪≫ eqToIso htK_eq.symm⟩
    let c₂ : Limits.CategoricalPullback (jV.left.app ⟨op K⟩).toFunctor (tK.app ⟨op K⟩).toFunctor :=
      ⟨v₂, idK, eqToIso htK_eq.symm⟩
    let x₁ : R.space.obj (op K) := pt R.space (E.inverse.obj c₁)
    let x₂ : R.space.obj (op K) := pt R.space (E.inverse.obj c₂)
    have htoBase : ∀ c : Limits.CategoricalPullback (jV.left.app ⟨op K⟩).toFunctor (tK.app ⟨op K⟩).toFunctor,
        c.snd = idK → R.toBase.app (op K) (pt R.space (E.inverse.obj c)) = 𝟙 K := by
      intro c hc
      have h1 : R.toBase.app (op K) (pt R.space (E.inverse.obj c)) =
          pt (yoneda.obj K) ((E.inverse ⋙ E.functor).obj c).snd := rfl
      have h2 := hom_eq (yoneda.obj K) (E.counitIso.app c).hom.snd
      have h3 : pt (yoneda.obj K) c.snd = 𝟙 K := by
        rw [hc]
        rfl
      exact h1.trans (h2.trans h3)
    have hx₁ : R.toBase.app (op K) x₁ = 𝟙 K := htoBase c₁ rfl
    have hx₂ : R.toBase.app (op K) x₂ = 𝟙 K := htoBase c₂ rfl
    let qOpen : Wopen ⟶ K := yoneda.preimage (eW.inv ≫ R.toBase)
    let σ₁ : K ⟶ Wopen := eW.hom.app (op K) x₁
    let σ₂ : K ⟶ Wopen := eW.hom.app (op K) x₂
    have hσ₁ : σ₁ ≫ qOpen = 𝟙 K := by
      have h := ConcreteCategory.congr_hom (congr_app (yoneda.map_preimage (eW.inv ≫ R.toBase)) (op K)) σ₁
      have heW : eW.inv.app (op K) σ₁ = x₁ :=
        ConcreteCategory.congr_hom (congr_app eW.hom_inv_id (op K)) x₁
      change (yoneda.map qOpen).app (op K) σ₁ = 𝟙 K
      rw [h]
      change R.toBase.app (op K) (eW.inv.app (op K) σ₁) = 𝟙 K
      rw [heW, hx₁]
    have hσ₂ : σ₂ ≫ qOpen = 𝟙 K := by
      have h := ConcreteCategory.congr_hom (congr_app (yoneda.map_preimage (eW.inv ≫ R.toBase)) (op K)) σ₂
      have heW : eW.inv.app (op K) σ₂ = x₂ :=
        ConcreteCategory.congr_hom (congr_app eW.hom_inv_id (op K)) x₂
      change (yoneda.map qOpen).app (op K) σ₂ = 𝟙 K
      rw [h]
      change R.toBase.app (op K) (eW.inv.app (op K) σ₂) = 𝟙 K
      rw [heW, hx₂]
    have hσ_eq : σ₁ = σ₂ := (cancel_mono qOpen).1 (hσ₁.trans hσ₂.symm)
    have hx_eq : x₁ = x₂ := by
      have h1 : eW.inv.app (op K) σ₁ = x₁ :=
        ConcreteCategory.congr_hom (congr_app eW.hom_inv_id (op K)) x₁
      have h2 : eW.inv.app (op K) σ₂ = x₂ :=
        ConcreteCategory.congr_hom (congr_app eW.hom_inv_id (op K)) x₂
      rw [← h1, hσ_eq, h2]
    let m_c_fst : v₁ ⟶ v₂ :=
      (E.counitIso.app c₁).inv.fst ≫
        ((R.equiv (op K)).map (homOfEq R.space hx_eq)).fst ≫
        (E.counitIso.app c₂).hom.fst
    -- Apply `g.left` to `m_c_fst : v₁ ⟶ v₂` to obtain `αO ≫ γO = αT ≫ γ`.
    rcases htO_g with ⟨mO_g⟩
    rcases hTV_g with ⟨mTV_g⟩
    have hg1 : pt (yoneda.obj 𝔸(PUnit.{u + 1}; B))
        ((g.left.app ⟨op K⟩).toFunctor.obj v₁) = αO ≫ γO :=
      hom_eq (yoneda.obj 𝔸(PUnit.{u + 1}; B)) ((mO_g.app ⟨op K⟩).toNatTrans.app (mk αO))
    have hg2 : pt (yoneda.obj 𝔸(PUnit.{u + 1}; B))
        ((g.left.app ⟨op K⟩).toFunctor.obj v₂) = αT ≫ γ :=
      hom_eq (yoneda.obj 𝔸(PUnit.{u + 1}; B)) ((mTV_g.app ⟨op K⟩).toNatTrans.app (mk αT))
    have hg_eq := hom_eq (yoneda.obj 𝔸(PUnit.{u + 1}; B)) ((g.left.app ⟨op K⟩).toFunctor.map m_c_fst)
    have hfin : αO ≫ γO = αT ≫ γ := hg1.symm.trans (hg_eq.trans hg2)
    simpa [αO, αT, Category.assoc] using hfin
  -- Step 7: Evaluate `hγ_eq` on `coord` and cancel the injective field map `φ₁`.
  have hφ_eq :
      φ₁.hom ((Scheme.ΓSpecIso (.of (FractionRing A))).hom
          ((ηO ≫ γO).appTop (AffineSpace.coord B PUnit.unit))) =
        φ₁.hom (ρ f) := by
    have htop := congrArg (fun m : K ⟶ 𝔸(PUnit.{u + 1}; B) =>
      (Scheme.ΓSpecIso (.of F)).hom (m.appTop (AffineSpace.coord B PUnit.unit))) hγ_eq
    have hlhs : (Scheme.ΓSpecIso (.of F)).hom
        ((s₁ ≫ ηO ≫ γO).appTop (AffineSpace.coord B PUnit.unit)) =
        φ₁.hom ((Scheme.ΓSpecIso (.of (FractionRing A))).hom
          ((ηO ≫ γO).appTop (AffineSpace.coord B PUnit.unit))) := by
      have h1 : (s₁ ≫ ηO ≫ γO).appTop ≫ (Scheme.ΓSpecIso (.of F)).hom =
          (ηO ≫ γO).appTop ≫ (Scheme.ΓSpecIso (.of (FractionRing A))).hom ≫ φ₁ := by
        rw [Scheme.Hom.comp_appTop, Category.assoc]
        congr 1
        exact Scheme.ΓSpecIso_naturality φ₁
      exact ConcreteCategory.congr_hom h1 (AffineSpace.coord B PUnit.unit)
    have hrhs : (Scheme.ΓSpecIso (.of F)).hom
        ((s₂ ≫ T.fromSpecStalk (genericPoint T) ≫ γ).appTop (AffineSpace.coord B PUnit.unit)) =
        φ₂.hom (T.germToFunctionField ⊤ (γ.appTop (AffineSpace.coord B PUnit.unit))) := by
      have h1 : (s₂ ≫ T.fromSpecStalk (genericPoint T) ≫ γ).appTop ≫ (Scheme.ΓSpecIso (.of F)).hom =
          γ.appTop ≫ T.germToFunctionField ⊤ ≫ φ₂ := by
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc, Category.assoc]
        congr 1
        rw [Scheme.fromSpecStalk_appTop]
        simp only [Category.assoc]
        have htop_id : (Spec T.functionField).presheaf.map (homOfLE le_top).op = 𝟙 _ :=
          (Spec T.functionField).presheaf.map_id _
        rw [htop_id, Category.id_comp]
        exact congrArg (T.presheaf.germ ⊤ (genericPoint T) trivial ≫ ·)
          (hSpec_appTop (R := T.functionField) (S := .of F) φ₂)
      exact ConcreteCategory.congr_hom h1 (AffineSpace.coord B PUnit.unit)
    rw [hlhs, hrhs, ← hfT] at htop
    have hφf : φ₂.hom (AlgebraicGeometry.Scheme.Hom.functionFieldMap i f) = φ₁.hom (ρ f) :=
      (ConcreteCategory.congr_hom hφ f).symm
    exact htop.trans hφf
  exact (RingHom.injective φ₁.hom hφ_eq).symm

end HodgeAtoms.Stack.IntegralSubstack
