module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.stable_image_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits.proper_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.of_geometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.free_point_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_generators.local_equality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_good_quotient
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.marked_open_preservation.unit_weight_smooth

/-!
# The quotient of the free locus of a smooth torus variety is smooth
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- A morphism whose composite with an equivariant monomorphism is equivariant is equivariant. -/
private theorem isModHom_of_comp_mono {C : Type*} [Category* C] [MonoidalCategory C]
    {G A B E : C} [MonObj G] [ModObj G A] [ModObj G B] [ModObj G E] (f : A ⟶ B) (m : B ⟶ E)
    [Mono m] [IsModHom G m] (g : A ⟶ E) [IsModHom G g] (h : f ≫ m = g) : IsModHom G f := by
  subst h
  refine ⟨(cancel_mono m).1 ?_⟩
  have h1 := IsModHom.smul_hom (A := G) (f := f ≫ m)
  have h2 := IsModHom.smul_hom (A := G) (f := m)
  rw [MonoidalCategory.MonoidalLeftAction.actionHomRight_comp, Category.assoc] at h1
  rw [Category.assoc, Category.assoc, h2]
  exact h1

/-- A closed point with trivial stabilizer on an affine scheme, with closed orbit, has a
function of weight one which does not vanish there. -/
private theorem exists_weight_one_mem_basicOpen {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V]
    [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] [IsAffine V]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)) (p : closedPoints V)
    (hclosed : IsClosed (Set.range (ClosedPointAction.orbit v p).left))
    (hfree : let := ClosedPointAction.action v
             MulAction.stabilizer Kˣ p = ⊥) :
    ∃ h : Γ(V, ⊤), p.val ∈ V.basicOpen h ∧
      @IsWeightFunction K _ (Over.mk v)
        (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) 1 h := by
  have htop := torificStalkCharacterIdeal_eq_top_of_trivial_stabilizer v p 1 hfree
  rw [torificStalkCharacterIdeal_eq_map_span_weight v normal p hclosed 1] at htop
  by_contra hc
  push Not at hc
  refine (IsLocalRing.maximalIdeal.isMaximal (V.presheaf.stalk p.val)).ne_top
    (top_le_iff.1 (htop ▸ ?_))
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
  intro a ha
  rw [SetLike.mem_coe, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
  intro hu
  exact hc a ((V.mem_basicOpen a p.val trivial).2 hu) ha

/-- Let a smooth normal variety `V` with a torus action have an affine invariant morphism to a
separated scheme, and let `pi` be a geometric quotient of the open `U` of points without a limit
at one end. If `W` is a set of points whose closed points have trivial stabilizer and closed
orbit, then the image of `W` in the quotient, when open, is smooth. -/
theorem smooth_geometricQuotient_image_of_free
    {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] [Smooth v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (Q : Over 𝐒) [IsSeparated Q.hom] (q : Over.mk v ⟶ Q) [IsAffineHom q.left]
    (hinv : γ[𝐆, Over.mk v] ≫ q = snd 𝐆 (Over.mk v) ≫ q) (e : Bool)
    {U : V.Opens} (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U)
    (stable : let := ClosedPointAction.action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ U → (u • y).val ∈ U)
    {P : Scheme} (p : P ⟶ 𝐒) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk p)
    (geometric : (quotients v normal).2.2.1 U stable p pi)
    (W : V.Opens)
    (hfree : ∀ x : closedPoints V, x.val ∈ W →
      let := ClosedPointAction.action v
      MulAction.stabilizer Kˣ x = ⊥)
    (horb : ∀ x : closedPoints V, x.val ∈ W →
      IsClosed (Set.range (ClosedPointAction.orbit v x).left))
    (Vm : P.Opens) (hVm : (Vm : Set P) = pi.left '' {x : U.toScheme | x.val ∈ W}) :
    Smooth (Vm.ι ≫ p) := by
  let := ClosedPointAction.openAction v U stable
  obtain ⟨hPint, hPsep, hPlft, hPqc, inv, -, -, -⟩ :=
    (quotients_geometric_iff v normal U stable p pi).1 geometric
  obtain ⟨⟨actU, hp, hgood, hmodU⟩, -⟩ :=
    affineGoodQuotient_of_geometricQuotient_of_no_limit v normal Q q hinv e hU stable p pi
      geometric
  have : IsAffineHom pi.left := hgood.1
  have : LocallyOfFiniteType p := hPlft
  have hJP : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace p
  have hJV : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  have hJU : JacobsonSpace U.toScheme := LocallyOfFiniteType.jacobsonSpace (U.ι ≫ v)
  let piU : U.toScheme ⟶ P := pi.left
  have key : ∀ y : P, IsClosed ({y} : Set P) → y ∈ Vm →
      ∃ R : P.Opens, y ∈ R ∧ R ≤ Vm ∧ Smooth (R.ι ≫ p) := by
    intro y hy hyV
    -- a closed point of `U` over `y` which lies in `W`
    have hyim : y ∈ pi.left '' {x : U.toScheme | x.val ∈ W} := hVm ▸ hyV
    obtain ⟨u₀, hu₀W, hu₀y⟩ := hyim
    obtain ⟨x, ⟨hxW, hxy⟩, hxc⟩ := nonempty_inter_closedPoints
      (Z := ({z : U.toScheme | U.ι z ∈ W} : Set U.toScheme) ∩ piU ⁻¹' {y}) ⟨u₀, hu₀W, hu₀y⟩
      ((W.isOpen.preimage U.ι.continuous).isLocallyClosed.inter
        (hy.preimage piU.continuous).isLocallyClosed)
    replace hxy : pi.left x = y := hxy
    have hxV : U.ι x ∈ closedPoints V := by
      have h := U.ι.isOpenEmbedding.preimage_closedPoints
      exact (Set.ext_iff.1 h x).2 hxc
    let xV : closedPoints V := ⟨U.ι x, hxV⟩
    have hxVW : xV.val ∈ W := hxW
    obtain ⟨T, hT, hyT, hTV⟩ := exists_isAffineOpen_mem_and_subset hyV
    -- the chart `D0`, the preimage of `T`
    have hpt : ∀ (u : Kˣ) (z : closedPoints U.toScheme),
        let := ClosedPointAction.action (U.ι ≫ v)
        pi.left (u • z).val = pi.left z.val := by
      intro u z _
      rw [ClosedPointAction.translation_apply]
      have h := translation_comp_of_invariant (U.ι ≫ v) (Q := Over.mk p) pi inv u
      exact congrArg (fun g : U.toScheme ⟶ P => g z.val) (congrArg Over.Hom.left h)
    have hst : ∀ R : P.Opens,
        let := ClosedPointAction.action (U.ι ≫ v)
        ∀ (u : Kˣ) (z : closedPoints U.toScheme), z.val ∈ pi.left ⁻¹ᵁ R →
          (u • z).val ∈ pi.left ⁻¹ᵁ R := by
      intro R _ u z hz
      change pi.left (u • z).val ∈ R
      rw [hpt u z]
      exact hz
    let D0 : U.toScheme.Opens := pi.left ⁻¹ᵁ T
    have hD0 : IsAffine D0.toScheme := hT.preimage pi.left
    have hxD0 : x ∈ D0 := by
      change pi.left x ∈ T
      rw [hxy]
      exact hyT
    let := ClosedPointAction.openAction (U.ι ≫ v) D0 (hst T)
    let v0 : D0.toScheme ⟶ 𝐒 := D0.ι ≫ U.ι ≫ v
    let : ModObj 𝐆 (Over.mk v0) := ClosedPointAction.openAction (U.ι ≫ v) D0 (hst T)
    have : Nonempty D0.toScheme := ⟨⟨x, hxD0⟩⟩
    have : Nonempty U.toScheme := ⟨x⟩
    have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have : IsIntegral D0.toScheme := isIntegral_of_isOpenImmersion D0.ι
    have : QuasiCompact v0 := inferInstance
    let j0 : D0.toScheme ⟶ V := D0.ι ≫ U.ι
    have hnormal0 : ∀ z : D0.toScheme, IsIntegrallyClosed (D0.toScheme.presheaf.stalk z) := by
      intro z
      have := normal (j0 z)
      exact IsIntegrallyClosed.of_equiv (asIso (j0.stalkMap z)).commRingCatIsoToRingEquiv
    have hx0c : (⟨x, hxD0⟩ : D0.toScheme) ∈ closedPoints D0.toScheme := by
      have h := D0.ι.isOpenEmbedding.preimage_closedPoints
      exact (Set.ext_iff.1 h ⟨x, hxD0⟩).1 hxc
    let x0 : closedPoints D0.toScheme := ⟨⟨x, hxD0⟩, hx0c⟩
    have : IsModHom 𝐆 (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v) :=
      ClosedPointAction.openAction_equivariant v U stable
    have : IsModHom 𝐆 (Over.homMk D0.ι rfl : Over.mk v0 ⟶ Over.mk (U.ι ≫ v)) :=
      ClosedPointAction.openAction_equivariant (U.ι ≫ v) D0 (hst T)
    let f0 : Over.mk v0 ⟶ Over.mk v :=
      (Over.homMk D0.ι rfl : Over.mk v0 ⟶ Over.mk (U.ι ≫ v)) ≫ Over.homMk U.ι rfl
    have : IsModHom 𝐆 f0 := by dsimp only [f0]; infer_instance
    have hf0 : f0.left x0.val = xV.val := rfl
    have hfree0 : let := ClosedPointAction.action v0
        MulAction.stabilizer Kˣ x0 = ⊥ := by
      intro _
      let := ClosedPointAction.action v
      rw [Subgroup.eq_bot_iff_forall]
      intro u hu
      have h1 : f0.left (u • x0).val = (u • xV).val :=
        left_smul_closedPoint (v := v) (w := v0) f0 hf0 u
      rw [MulAction.mem_stabilizer_iff.1 hu] at h1
      have h2 : u • xV = xV := Subtype.ext (h1.symm.trans hf0)
      have h3 := hfree xV hxVW
      rw [Subgroup.eq_bot_iff_forall] at h3
      exact h3 u (MulAction.mem_stabilizer_iff.2 h2)
    have horb0 : IsClosed (Set.range (ClosedPointAction.orbit v0 x0).left) := by
      have h1 := congrArg Over.Hom.left (orbit_comp_of_isModHom (v := v) (w := v0) f0 hf0)
      have hinj : Function.Injective j0 := j0.isOpenEmbedding.injective
      have h2 : Set.range (ClosedPointAction.orbit v0 x0).left =
          j0 ⁻¹' Set.range (ClosedPointAction.orbit v xV).left := by
        rw [← h1]
        change _ = j0 ⁻¹' Set.range (j0 ∘ (ClosedPointAction.orbit v0 x0).left)
        rw [Set.range_comp, hinj.preimage_image]
      rw [h2]
      exact (horb xV hxVW).preimage j0.continuous
    obtain ⟨h, hxh, hw⟩ := exists_weight_one_mem_basicOpen v0 hnormal0 x0 horb0 hfree0
    -- the image of the nonvanishing locus of `h` is open
    let B : U.toScheme.Opens := D0.ι ''ᵁ D0.toScheme.basicOpen h
    let W' : V.Opens := U.ι ''ᵁ B
    have hBst : let := ClosedPointAction.action (U.ι ≫ v)
        ∀ (u : Kˣ) (z : closedPoints U.toScheme), z.val ∈ B → (u • z).val ∈ B := by
      intro _ u z hz
      let := ClosedPointAction.action v0
      obtain ⟨z', hz', hzz⟩ := hz
      have hz'c : z' ∈ closedPoints D0.toScheme := by
        have h' := D0.ι.isOpenEmbedding.preimage_closedPoints
        refine (Set.ext_iff.1 h' z').1 ?_
        change D0.ι z' ∈ closedPoints U.toScheme
        rw [show D0.ι z' = z.val from hzz]
        exact z.2
      have h1 := left_smul_closedPoint (v := U.ι ≫ v) (w := v0)
        (Over.homMk D0.ι rfl : Over.mk v0 ⟶ Over.mk (U.ι ≫ v)) (x := ⟨z', hz'c⟩) (y := z) hzz u
      refine ⟨(u • (⟨z', hz'c⟩ : closedPoints D0.toScheme)).val, ?_, h1⟩
      rw [ClosedPointAction.translation_apply]
      change z' ∈ (ClosedPointAction.translation v0 u).hom.left ⁻¹ᵁ D0.toScheme.basicOpen h
      rw [show (ClosedPointAction.translation v0 u).hom.left ⁻¹ᵁ D0.toScheme.basicOpen h =
          D0.toScheme.basicOpen ((ClosedPointAction.translation v0 u).hom.left.appTop h) from
          Scheme.preimage_basicOpen_top _ _, translation_appTop_of_isWeightFunction K v0 u hw,
        Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit]
      · exact ⟨trivial, hz'⟩
      · exact ((u ^ (1 : ℤ)).isUnit.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).map
          v0.appTop.hom
    have hW'st : let := ClosedPointAction.action v
        ∀ (u : Kˣ) (z : closedPoints V), z.val ∈ W' → (u • z).val ∈ W' := by
      intro _ u z hz
      let := ClosedPointAction.action (U.ι ≫ v)
      obtain ⟨z', hz', hzz⟩ := hz
      have hz'c : z' ∈ closedPoints U.toScheme := by
        have h' := U.ι.isOpenEmbedding.preimage_closedPoints
        refine (Set.ext_iff.1 h' z').1 ?_
        change U.ι z' ∈ closedPoints V
        rw [show U.ι z' = z.val from hzz]
        exact z.2
      have h1 := left_smul_closedPoint (v := v) (w := U.ι ≫ v)
        (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v) (x := ⟨z', hz'c⟩) (y := z) hzz u
      exact ⟨_, hBst u ⟨z', hz'c⟩ hz', h1⟩
    have hmemW' : ∀ z : U.toScheme, z.val ∈ W' ↔ z ∈ B := by
      intro z
      exact ⟨fun ⟨z', hz', hzz⟩ => U.ι.isOpenEmbedding.injective hzz ▸ hz',
        fun hz => ⟨z, hz, rfl⟩⟩
    have hopen := geometricQuotient_stable_image_isOpen v normal U stable p pi geometric W' hW'st
    have hyim' : y ∈ pi.left '' {z : U.toScheme | z.val ∈ W'} :=
      ⟨x, (hmemW' x).2 ⟨⟨x, hxD0⟩, hxh, rfl⟩, hxy⟩
    obtain ⟨R, hR, hyR, hRsub⟩ := exists_isAffineOpen_mem_and_subset
      (U := T ⊓ ⟨_, hopen⟩) (x := y) ⟨hyT, hyim'⟩
    have hRT : R ≤ T := fun z hz => (hRsub hz).1
    refine ⟨R, hyR, fun z hz => hTV (hRT hz), ?_⟩
    let D : U.toScheme.Opens := pi.left ⁻¹ᵁ R
    have hDaff : IsAffine D.toScheme := hR.preimage pi.left
    have hRaff : IsAffine R.toScheme := hR
    have hDB : D ≤ B := by
      intro z hz
      have h1 : z ∈ pi.left ⁻¹' (pi.left '' {z : U.toScheme | z.val ∈ W'}) := (hRsub hz).2
      rw [geometricQuotient_preimage_image_eq v normal U stable p pi geometric W' hW'st] at h1
      exact (hmemW' z).1 h1
    have hDD0 : D ≤ D0 := fun z hz => hRT hz
    let i : D.toScheme ⟶ D0.toScheme := U.toScheme.homOfLE hDD0
    have hi : i ≫ D0.ι = D.ι := U.toScheme.homOfLE_ι hDD0
    let h' : Γ(D.toScheme, ⊤) := i.appTop h
    have hunit : IsUnit h' := by
      refine D.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ h' fun z _ => ?_
      have h1 : z ∈ i ⁻¹ᵁ D0.toScheme.basicOpen h := by
        obtain ⟨w, hw', hwz⟩ := hDB z.2
        have h2 : i z = w := by
          apply D0.ι.isOpenEmbedding.injective
          refine Eq.trans ?_ (show D0.ι w = z.val from hwz).symm
          rw [← Scheme.Hom.comp_apply, hi]
          rfl
        change i z ∈ D0.toScheme.basicOpen h
        rw [h2]
        exact hw'
      rw [Scheme.preimage_basicOpen_top] at h1
      exact (D.toScheme.mem_basicOpen h' z trivial).1 h1
    let := ClosedPointAction.openAction (U.ι ≫ v) D (hst R)
    let vD : D.toScheme ⟶ 𝐒 := D.ι ≫ U.ι ≫ v
    let : ModObj 𝐆 (Over.mk vD) := ClosedPointAction.openAction (U.ι ≫ v) D (hst R)
    have : IsModHom 𝐆 (Over.homMk D.ι rfl : Over.mk vD ⟶ Over.mk (U.ι ≫ v)) :=
      ClosedPointAction.openAction_equivariant (U.ι ≫ v) D (hst R)
    let actD : ModObj 𝐆ₘ (Over.mk vD) := Mod.scalarRestriction (gmHom).hom.hom (Over.mk vD)
    let act0 : ModObj 𝐆ₘ (Over.mk v0) := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v0)
    let actV : ModObj 𝐆ₘ (Over.mk v) := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
    let := actU
    let ii : Over.mk vD ⟶ Over.mk v0 := Over.homMk i (by
      change i ≫ D0.ι ≫ U.ι ≫ v = D.ι ≫ U.ι ≫ v
      rw [← Category.assoc, hi])
    have : Mono (Over.homMk D0.ι rfl : Over.mk v0 ⟶ Over.mk (U.ι ≫ v)) :=
      Over.mono_of_mono_left _
    have : IsModHom 𝐆 ii := isModHom_of_comp_mono ii
      (Over.homMk D0.ι rfl : Over.mk v0 ⟶ Over.mk (U.ι ≫ v)) (Over.homMk D.ι rfl)
      (Over.OverMorphism.ext hi)
    have : IsModHom 𝐆ₘ ii := Mod.scalarRestriction_hom (gmHom).hom.hom _ _ ii
    have hw' : @IsWeightFunction K _ (Over.mk vD) actD 1 h' := hw.pullback ii
    let iY : Over.mk vD ⟶ Over.mk (U.ι ≫ v) := Over.homMk D.ι rfl
    let jU : Over.mk (U.ι ≫ v) ⟶ Over.mk v := Over.homMk U.ι rfl
    have : Mono jU := Over.mono_of_mono_left _
    have : IsModHom 𝐆ₘ jU := hmodU
    have : IsModHom 𝐆 (iY ≫ jU) := by dsimp only [iY, jU]; infer_instance
    have : IsModHom 𝐆ₘ (iY ≫ jU) :=
      Mod.scalarRestriction_hom (gmHom).hom.hom _ _ (iY ≫ jU)
    have hmod : IsModHom 𝐆ₘ iY := isModHom_of_comp_mono iY jU (iY ≫ jU) rfl
    let q' : Over.mk vD ⟶ Over.mk (R.ι ≫ p) := Over.homMk (pi.left ∣_ R) (by
      change (pi.left ∣_ R) ≫ R.ι ≫ p = D.ι ≫ U.ι ≫ v
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
      exact congrArg (D.ι ≫ ·) (Over.w pi))
    let iQ : Over.mk (R.ι ≫ p) ⟶ Over.mk p := Over.homMk R.ι rfl
    have : Mono iQ := Over.mono_of_mono_left _
    have hcompat : q' ≫ iQ = iY ≫ pi :=
      Over.OverMorphism.ext (morphismRestrict_ι pi.left R)
    have hq' : actD.smul ≫ q' = snd 𝐆ₘ (Over.mk vD) ≫ q' := by
      rw [← cancel_mono iQ, Category.assoc, Category.assoc, hcompat, ← Category.assoc,
        IsModHom.smul_hom (A := 𝐆ₘ) (f := iY), Category.assoc,
        show actU.smul ≫ pi = snd _ _ ≫ pi from hp]
      exact whiskerLeft_snd_assoc _ _ _
    have hgood' := affineGoodQuotient_restrict_preimage 𝐆ₘ (Over.mk (U.ι ≫ v)) (Over.mk p)
      actU pi hp hgood R hR actD iY rfl iQ rfl q' hq' hmod hcompat rfl
    have : IsAffine (Over.mk vD).left := hDaff
    have : IsAffine (Over.mk (R.ι ≫ p)).left := hRaff
    have hsm : Smooth (pi.left ∣_ R) :=
      smooth_of_isUnit_weight_one K (Over.mk vD) (Over.mk (R.ι ≫ p)) q'
        (congrArg Over.Hom.left hq') hgood' h' hunit hw'
    have hcomp : Smooth ((pi.left ∣_ R) ≫ R.ι ≫ p) := by
      have h1 : (pi.left ∣_ R) ≫ R.ι ≫ p = D.ι ≫ U.ι ≫ v := Over.w q'
      rw [h1]
      infer_instance
    exact SmoothArtin.smooth_of_comp_smooth_surjective (pi.left ∣_ R) (R.ι ≫ p) hsm hgood'.2.1
      hcomp
  -- glue over the closed points
  have hJm : JacobsonSpace Vm.toScheme := LocallyOfFiniteType.jacobsonSpace (Vm.ι ≫ p)
  have key' : ∀ z : closedPoints Vm.toScheme,
      ∃ R : P.Opens, Vm.ι z.val ∈ R ∧ R ≤ Vm ∧ Smooth (R.ι ≫ p) := by
    intro z
    refine key _ ?_ z.val.2
    have h := Vm.ι.isOpenEmbedding.preimage_closedPoints
    exact (Set.ext_iff.1 h z.val).2 z.2
  choose R hzR hRV hR using key'
  have htop : ⨆ z, Vm.ι ⁻¹ᵁ R z = ⊤ := by
    rw [eq_top_iff]
    intro w _
    by_contra hw
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
      (Z := ((⨆ z, Vm.ι ⁻¹ᵁ R z : Vm.toScheme.Opens) : Set Vm.toScheme)ᶜ) ⟨w, hw⟩
      (TopologicalSpace.Opens.isOpen _).isClosed_compl.isLocallyClosed
    exact hz (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨z, hzc⟩, hzR ⟨z, hzc⟩⟩)
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth)
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) _ htop).2 fun z => ?_
  have := hR z
  have h1 : (Vm.ι ⁻¹ᵁ R z).ι ≫ Vm.ι ≫ p = (Vm.ι ∣_ R z) ≫ (R z).ι ≫ p := by
    rw [← Category.assoc, ← Category.assoc, morphismRestrict_ι]
  rw [h1]
  infer_instance

end HodgeAtoms
