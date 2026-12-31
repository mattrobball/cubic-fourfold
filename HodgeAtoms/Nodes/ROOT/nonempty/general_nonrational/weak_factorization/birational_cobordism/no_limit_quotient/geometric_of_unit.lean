module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.weight_of_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.orbit_space_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.chart_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Good quotients covered by invertible functions of nonzero weight are geometric

If the quotient is covered by affine opens over which there is an invertible function of nonzero
weight, then all orbits over these opens are closed, so the fibres over closed points are single
orbits and the quotient morphism is a topological quotient map.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

/-- The pullback of a function multiplied by a constant under an endomorphism is multiplied by that
constant under any endomorphism of the source compatible with it. -/
theorem appLE_appLE_of_comp {S X X' : Scheme} (x : X ⟶ S) (x' : X' ⟶ S) (i : X' ⟶ X)
    (hx : i ≫ x = x') {O : X.Opens} {O' : X'.Opens} (hi : O' ≤ i ⁻¹ᵁ O) (t : X ⟶ X)
    (t' : X' ⟶ X') (ht : t' ≫ i = i ≫ t) (hle : O ≤ t ⁻¹ᵁ O) (hle' : O' ≤ t' ⁻¹ᵁ O')
    (c : Γ(S, ⊤)) {h : Γ(X, O)}
    (hh : t.appLE O O hle h = X.presheaf.map (homOfLE le_top).op (x.appTop c) * h) :
    t'.appLE O' O' hle' (i.appLE O O' hi h) =
      X'.presheaf.map (homOfLE le_top).op (x'.appTop c) * i.appLE O O' hi h := by
  subst hx
  have h1 : i.appLE O O' hi ≫ t'.appLE O' O' hle' = t.appLE O O hle ≫ i.appLE O O' hi := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [ht]
  have h3 := ConcreteCategory.congr_hom h1 h
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hh, map_mul] at h3
  refine h3.trans (congrArg (· * i.appLE O O' hi h) ?_)
  rw [← ConcreteCategory.comp_apply (X.presheaf.map (homOfLE le_top).op),
    Scheme.Hom.map_appLE, ← ConcreteCategory.comp_apply x.appTop,
    ← ConcreteCategory.comp_apply (i ≫ x).appTop]
  refine ConcreteCategory.congr_hom (?_ : _ = (i ≫ x).appTop ≫ X'.presheaf.map _) c
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  rfl

/-- The pullback to all of the source of a function multiplied by a constant under an endomorphism
is multiplied by that constant under any endomorphism of the source compatible with it. -/
private theorem appTop_appLE_of_comp {S X X' : Scheme} (x : X ⟶ S) (x' : X' ⟶ S) (i : X' ⟶ X)
    (hx : i ≫ x = x') (O : X.Opens) (hi : ⊤ ≤ i ⁻¹ᵁ O) (t : X ⟶ X) (t' : X' ⟶ X')
    (ht : t' ≫ i = i ≫ t) (hle : O ≤ t ⁻¹ᵁ O) (c : Γ(S, ⊤)) (h : Γ(X, O))
    (hh : t.appLE O O hle h = X.presheaf.map (homOfLE le_top).op (x.appTop c) * h) :
    t'.appTop (i.appLE O ⊤ hi h) = x'.appTop c * i.appLE O ⊤ hi h := by
  have h1 := appLE_appLE_of_comp x x' i hx hi t t' ht hle le_top c hh
  have h2 : t'.appLE ⊤ ⊤ le_top = t'.appTop := Scheme.Hom.appLE_eq_app t'
  have h3 : X'.presheaf.map (homOfLE (le_top : (⊤ : X'.Opens) ≤ ⊤)).op (x'.appTop c) =
      x'.appTop c := ConcreteCategory.congr_hom (X'.presheaf.map_id (.op ⊤)) _
  rwa [h2, h3] at h1

/-- The powers of two in a field of characteristic zero are distinct. -/
private theorem injective_two_zpow [CharZero K] :
    Function.Injective fun i : ℤ => (Units.mk0 (2 : K) two_ne_zero) ^ i := by
  intro m n hmn
  have h5 : (((2 : ℚ) ^ m : ℚ) : K) = (((2 : ℚ) ^ n : ℚ) : K) := by
    have h6 := congrArg (Units.val : Kˣ → K) hmn
    simpa using h6
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) (by exact_mod_cast h5)

variable [IsAlgClosed K]

/-- Two rational points with the same underlying point are equal. -/
private theorem unitPoint_ext (Y : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType Y.hom]
    {a b : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Y}
    (h : a.left (IsLocalRing.closedPoint K) = b.left (IsLocalRing.closedPoint K)) : a = b := by
  have h1 : (pointEquivClosedPoint Y.hom ⟨a.left, Over.w a⟩ : closedPoints Y.left) =
      pointEquivClosedPoint Y.hom ⟨b.left, Over.w b⟩ := by
    apply Subtype.ext
    rw [pointEquivClosedPoint_apply_coe, pointEquivClosedPoint_apply_coe]
    exact h
  exact Over.OverMorphism.ext (congrArg Subtype.val ((pointEquivClosedPoint Y.hom).injective h1))

section

variable [CharZero K] {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V]
  [LocallyOfFiniteType v] [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
  (Y : Over (Spec (CommRingCat.of K))) [IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
  (p : Over.mk v ⟶ Y)

omit [IsAlgClosed K] [CharZero K] [IsIntegral V] [LocallyOfFiniteType v] [IsIntegral Y.left]
  [LocallyOfFiniteType Y.hom] in
/-- Translations preserve an invariant morphism. -/
private theorem translation_comp_quotient
    (hp : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      act.smul ≫ p = snd 𝔾 (Over.mk v) ≫ p) (u : Kˣ) :
    (translation v u).hom ≫ p = p := by
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
  obtain ⟨t, ht, -⟩ := exists_groupPoint_of_unit K u
  rw [← translation_gmToSplit K v t u ((ht K).trans (Units.ext rfl))]
  exact translation_hom_comp_invariant 𝔾 (Over.mk v) Y p hp t

/-- Over an affine open `A` of the quotient with an invertible function of nonzero weight, the good
quotient restricts to an affine good quotient of an affine scheme all of whose orbits are
closed. -/
private theorem exists_closed_orbit_chart
    (hp : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      act.smul ≫ p = snd 𝔾 (Over.mk v) ≫ p)
    (hgood : affineGoodQuotient 𝔾 (Over.mk v) Y
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) p hp)
    {A : Y.left.Opens} (hA : IsAffineOpen A) {d : ℤ} (hd : d ≠ 0) (h : Γ(V, p.left ⁻¹ᵁ A))
    (hh : p.left ⁻¹ᵁ A ≤ V.basicOpen h)
    (htr : ∀ (u : Kˣ) (hle : p.left ⁻¹ᵁ A ≤ (translation v u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ A),
      (translation v u).hom.left.appLE _ _ hle h =
        V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h)
    (x : closedPoints V) (hx : p.left x.val ∈ A) :
    ∃ (V' Q' : Over 𝐒) (_ : IsAffine V'.left) (_ : IsAffine Q'.left)
      (_ : LocallyOfFiniteType V'.hom) (actV : ModObj 𝔾 V') (i : V' ⟶ Over.mk v) (j : Q' ⟶ Y)
      (π' : V' ⟶ Q') (hπ' : actV.smul ≫ π' = snd 𝔾 V' ≫ π'),
      affineGoodQuotient 𝔾 V' Q' actV π' hπ' ∧
      (let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v); IsModHom 𝔾 i) ∧
      IsOpenImmersion i.left ∧ IsOpenImmersion j.left ∧
      Set.range j.left = (A : Set Y.left) ∧ π' ≫ j = i ≫ p ∧
      (∀ z, p.left z ∈ A → z ∈ Set.range i.left) ∧
      ∀ q : 𝟙_ (Over 𝐒) ⟶ V', IsClosed (Set.range (TauCeti.orbitMap 𝔾 q).left) := by
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
  have hVi : IsIntegral (Over.mk v).left := ‹IsIntegral V›
  have hVf : LocallyOfFiniteType (Over.mk v).hom := ‹LocallyOfFiniteType v›
  let x₀ := (closedPointEquiv v).symm x
  have hx₀ : x₀.left (IsLocalRing.closedPoint K) = x.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have hr₀ : Set.range (x₀ ≫ p).left.base ⊆ (A : Set Y.left) := by
    rintro _ ⟨s, rfl⟩
    have hs : s = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
    subst hs
    change p.left (x₀.left (IsLocalRing.closedPoint K)) ∈ A
    rw [hx₀]
    exact hx
  obtain ⟨V', Q', hV', -, hf, hQ', -, -, actV, i, j, π', hπ', -, hg, hi, hio, hjo, hr, hcomm, hpb,
    -⟩ := exists_affine_restriction 𝔾 (Over.mk v) Y p hp hgood A hA x₀ hr₀
  refine ⟨V', Q', hV', hQ', hf, actV, i, j, π', hπ', hg, hi, hio, hjo, hr, hcomm, ?_, ?_⟩
  · intro z hz
    obtain ⟨c, hc⟩ : p.left z ∈ Set.range j.left := by
      rw [hr]
      exact hz
    obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback z c hc.symm
    refine ⟨hpb.isoPullback.inv y, ?_⟩
    rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst, hy]
  · have htop : (⊤ : V'.left.Opens) ≤ i.left ⁻¹ᵁ p.left ⁻¹ᵁ A := by
      intro w _
      have h1 : p.left (i.left w) = j.left (π'.left w) :=
        congrArg (fun k : V' ⟶ Y => k.left w) hcomm.symm
      change p.left (i.left w) ∈ A
      rw [h1, ← SetLike.mem_coe, ← hr]
      exact ⟨_, rfl⟩
    let u : Kˣ := Units.mk0 (2 : K) two_ne_zero
    obtain ⟨t, ht, -⟩ := exists_groupPoint_of_unit K u
    have hτ : (TauCeti.translation V' t).hom ≫ i = i ≫ (translation v u).hom := by
      rw [← translation_gmToSplit K v t u ((ht K).trans (Units.ext rfl))]
      exact TauCeti.translation_hom_comp t i
    have hle : p.left ⁻¹ᵁ A ≤ (translation v u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ A := by
      intro w hw
      have h1 : p.left ((translation v u).hom.left w) = p.left w :=
        congrArg (fun k : Over.mk v ⟶ Y => k.left w) (translation_comp_quotient v Y p hp u)
      change p.left ((translation v u).hom.left w) ∈ A
      rw [h1]
      exact hw
    have hunit : IsUnit (i.left.appLE _ ⊤ htop h) := by
      have h1 := (Scheme.isUnit_res_of_le_basicOpen V h hh).map (i.left.appLE _ ⊤ htop).hom
      have h2 := ConcreteCategory.congr_hom (Scheme.Hom.map_appLE i.left htop
        (homOfLE (hh.trans (V.basicOpen_le h))).op) h
      rw [ConcreteCategory.comp_apply] at h2
      exact h2 ▸ h1
    have hw : IsWeightFunction K V' d (i.left.appLE _ ⊤ htop h) :=
      isWeightFunction_of_translation K V' t u ht injective_two_zpow
        (appTop_appLE_of_comp v V'.hom i.left (Over.w i) _ htop _ _
          (congrArg Over.Hom.left hτ) hle _ h (htr u hle))
    exact fun q => isClosed_orbit_of_isUnit K V' hd hunit hw q

/-- Let the rank-one torus act on an integral scheme `V` of finite type over an algebraically
closed field of characteristic zero, with an affine good quotient `p : V ⟶ Y`. If every point of
`Y` lies in an affine open over which there is an invertible function that every translation by `u`
multiplies by `u ^ d`, with `d ≠ 0`, then `p` is a topological quotient map and its fibres over
closed points are single orbits. -/
theorem isQuotientMap_and_fibre_eq_orbit_of_isUnit
    (hp : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      act.smul ≫ p = snd 𝔾 (Over.mk v) ≫ p)
    (hgood : affineGoodQuotient 𝔾 (Over.mk v) Y
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) p hp)
    (H : ∀ y : Y.left, ∃ (A : Y.left.Opens) (d : ℤ) (h : Γ(V, p.left ⁻¹ᵁ A)), y ∈ A ∧
      IsAffineOpen A ∧ d ≠ 0 ∧ p.left ⁻¹ᵁ A ≤ V.basicOpen h ∧
      ∀ (u : Kˣ) (hle : p.left ⁻¹ᵁ A ≤ (translation v u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ A),
        (translation v u).hom.left.appLE _ _ hle h =
          V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) :
    Topology.IsQuotientMap p.left ∧
      (let := action v
        ∀ y : closedPoints Y.left, ∃ x : closedPoints V, p.left x.val = y.val ∧
          {z : closedPoints V | p.left z.val = y.val} = MulAction.orbit Kˣ x) := by
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
  let := action v
  have hJV : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
  have hJV' : JacobsonSpace (Over.mk v).left := hJV
  have hJY : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  have hsurj : Function.Surjective p.left :=
    (affineGoodQuotient_surjective 𝔾 (Over.mk v) Y p (congrArg Over.Hom.left hp) hgood).surj
  have hcl : ∀ y ∈ closedPoints Y.left, ∃ x : closedPoints V, p.left x.val = y := by
    intro y hy
    obtain ⟨x, hx⟩ := hsurj y
    obtain ⟨x', hx', hc⟩ := nonempty_inter_closedPoints (Z := p.left ⁻¹' {y}) ⟨x, hx⟩
      ((mem_closedPoints_iff.mp hy).preimage p.left.continuous).isLocallyClosed
    exact ⟨⟨x', hc⟩, hx'⟩
  refine ⟨Topology.isQuotientMap_iff_isClosed.mpr ⟨hsurj, fun C =>
    ⟨fun hC => hC.preimage p.left.continuous, fun hC => ?_⟩⟩, fun y => ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨A, d, h, hyA, hA, hd, hh, htr⟩ := H y
    obtain ⟨y₀, hy₀A, hy₀⟩ := nonempty_inter_closedPoints (Z := (A : Set Y.left)) ⟨y, hyA⟩
      A.isOpen.isLocallyClosed
    obtain ⟨x, hx⟩ := hcl y₀ hy₀
    obtain ⟨V', Q', _, _, _, actV, i, j, π', hπ', hg, hi, hio, hjo, hr, hcomm, -, -⟩ :=
      exists_closed_orbit_chart v Y p hp hgood hA hd h hh htr x (hx ▸ hy₀A)
    have hc : ∀ w, p.left (i.left w) = j.left (π'.left w) := fun w =>
      congrArg (fun k : V' ⟶ Y => k.left w) hcomm.symm
    have hsurj' : Function.Surjective π'.left :=
      (affineGoodQuotient_surjective 𝔾 V' Q' π' (congrArg Over.Hom.left hπ') hg).surj
    have hC' : j.left ⁻¹' C = π'.left '' (i.left ⁻¹' (p.left ⁻¹' C)) := by
      ext c
      constructor
      · intro hcC
        obtain ⟨w, rfl⟩ := hsurj' c
        refine ⟨w, ?_, rfl⟩
        change p.left (i.left w) ∈ C
        rw [hc]
        exact hcC
      · rintro ⟨w, hw, rfl⟩
        change j.left (π'.left w) ∈ C
        rw [← hc]
        exact hw
    have hcl' : IsClosed (j.left ⁻¹' C) := by
      rw [hC']
      refine isClosed_image_of_affineGoodQuotient K V' Q' π' (congrArg Over.Hom.left hπ') hg
        (hC.preimage i.left.continuous) fun t w hw => ?_
      have h1 : π'.left ((TauCeti.translation V' t).hom.left w) = π'.left w :=
        congrArg (fun k : V' ⟶ Q' => k.left w)
          (translation_hom_comp_invariant 𝔾 V' Q' π' hπ' t)
      change p.left (i.left ((TauCeti.translation V' t).hom.left w)) ∈ C
      rw [hc, h1, ← hc]
      exact hw
    obtain ⟨c, hcy⟩ : y ∈ Set.range j.left := by
      rw [hr]
      exact hyA
    refine ⟨j.left '' (j.left ⁻¹' C)ᶜ, ?_, j.left.isOpenEmbedding.isOpenMap _ hcl'.isOpen_compl,
      c, fun hcC => hy (hcy ▸ hcC), hcy⟩
    rintro _ ⟨c', hc', rfl⟩ hC''
    exact hc' hC''
  · obtain ⟨A, d, h, hyA, hA, hd, hh, htr⟩ := H y.val
    obtain ⟨x, hx⟩ := hcl y.val y.2
    refine ⟨x, hx, Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
    · obtain ⟨V', Q', _, _, _, actV, i, j, π', hπ', hg, hi, hio, hjo, hr, hcomm, hrange, hclosed⟩ :=
        exists_closed_orbit_chart v Y p hp hgood hA hd h hh htr x (hx ▸ hyA)
      have hval : ∀ w : closedPoints V,
          ((closedPointEquiv v).symm w).left (IsLocalRing.closedPoint K) = w.val := fun w => by
        rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
      have hlift : ∀ w : closedPoints V, p.left w.val = y.val →
          ∃ w' : 𝟙_ (Over 𝐒) ⟶ V', w' ≫ i = (closedPointEquiv v).symm w := by
        intro w hw
        have h1 : Set.range ((closedPointEquiv v).symm w).left ⊆ Set.range i.left := by
          rintro _ ⟨s, rfl⟩
          have hs : s = IsLocalRing.closedPoint K :=
            Subsingleton.elim (α := PrimeSpectrum K) _ _
          rw [hs, hval]
          exact hrange _ (hw ▸ hyA)
        refine ⟨Over.homMk (IsOpenImmersion.lift i.left ((closedPointEquiv v).symm w).left h1) ?_,
          Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
        rw [← Over.w i, ← Category.assoc, IsOpenImmersion.lift_fac]
        exact Over.w ((closedPointEquiv v).symm w)
      obtain ⟨x', hx'⟩ := hlift x hx
      obtain ⟨z', hz'⟩ := hlift z hz
      have hmono : Mono j := Over.mono_of_mono_left j
      have him : x' ≫ π' = z' ≫ π' := by
        rw [← cancel_mono j, Category.assoc, Category.assoc, hcomm, ← Category.assoc, hx',
          ← Category.assoc, hz']
        apply unitPoint_ext
        change p.left (((closedPointEquiv v).symm x).left (IsLocalRing.closedPoint K)) =
          p.left (((closedPointEquiv v).symm z).left (IsLocalRing.closedPoint K))
        rw [hval, hval, hx]
        exact hz.symm
      obtain ⟨t, ht⟩ := exists_translation_eq_of_affineGoodQuotient K V' Q' π'
        (congrArg Over.Hom.left hπ') hg x' z' (hclosed x') (hclosed z') him
      let u : Kˣ := multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K)
        (toUnit (Scheme.asOver (Spec (CommRingCat.of K)) 𝐒) ≫ t)
      have h2 : (closedPointEquiv v).symm x ≫ (translation v u).hom =
          (closedPointEquiv v).symm z := by
        rw [← hz', ← ht, ← translation_gmToSplit K v t u rfl, Category.assoc,
          TauCeti.translation_hom_comp t i, ← Category.assoc, hx']
      refine ⟨u, Subtype.ext ?_⟩
      change (u • x).val = z.val
      rw [translation_apply, ← hval x, ← hval z, ← h2]
      rfl
    · rintro ⟨u, rfl⟩
      change p.left (u • x).val = y.val
      rw [translation_apply, ← hx]
      exact congrArg (fun k : Over.mk v ⟶ Y => k.left x.val) (translation_comp_quotient v Y p hp u)

end

end HodgeAtoms
