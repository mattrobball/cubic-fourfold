module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_of_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.semi_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.semi_invariant_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.weight_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.translation
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The set without a limit has a geometric quotient

Let the rank-one torus act on a normal variety with an affine good quotient. The open set of points
without a limit at a given end has a geometric quotient, whose quotient morphism is affine and
which is separated over the good quotient.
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

/-- The target of a good quotient of an integral scheme is integral. -/
theorem isIntegral_of_affineGoodQuotient {S : Scheme} (G W Y : Over S) [GrpObj G] [ModObj G W]
    [IsIntegral W.left] (p : W ⟶ Y) (hp : γ[G, W] ≫ p = snd G W ≫ p)
    (hgood : affineGoodQuotient G W Y inferInstance p hp) : IsIntegral Y.left := by
  have hsurj : Function.Surjective p.left :=
    (affineGoodQuotient_surjective G W Y p (congrArg Over.Hom.left hp) hgood).surj
  have hinj := fun O => (affineGoodQuotient_sectionwise G W Y p (congrArg Over.Hom.left hp)
    hgood O).1
  refine ⟨?_, fun O hO => ?_⟩
  · obtain ⟨w⟩ : Nonempty W.left := inferInstance
    exact ⟨p.left w⟩
  · have : Nonempty (p.left ⁻¹ᵁ O) := by
      obtain ⟨y, hy⟩ := hO
      obtain ⟨w, rfl⟩ := hsurj y
      exact ⟨⟨w, hy⟩⟩
    exact Function.Injective.isDomain (p.left.app O).hom (hinj O)

/-- A morphism invariant under the multiplicative group acting through the rank-one split torus is
invariant under the split torus. -/
theorem invariant_of_gmToSplit {X Q : Over (Spec (CommRingCat.of K))}
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) X] (q : X ⟶ Q)
    (hq : let act := Mod.scalarRestriction (gmHom).hom.hom X
      act.smul ≫ q = snd 𝔾 X ≫ q) : γ[𝐆, X] ≫ q = snd 𝐆 X ≫ q := by
  have hiso := isIso_gmToSplit K
  have h1 : IsIso (gmHom).hom.hom := by
    have h2 : IsIso ((Grp.forget (Over 𝐒)).map (gmHom)) := inferInstance
    exact h2
  have h3 : (gmHom).hom.hom ▷ X ≫ γ[𝐆, X] ≫ q = (gmHom).hom.hom ▷ X ≫ snd 𝐆 X ≫ q := by
    rw [whiskerRight_snd_assoc, ← Category.assoc]
    exact hq
  exact (cancel_epi ((gmHom).hom.hom ▷ X)).mp h3

/-- A good quotient for the multiplicative group acting through the rank-one split torus is a good
quotient for the split torus. -/
theorem affineGoodQuotient_of_gmToSplit {X Q : Over (Spec (CommRingCat.of K))}
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) X] (q : X ⟶ Q)
    (hq : let act := Mod.scalarRestriction (gmHom).hom.hom X
      act.smul ≫ q = snd 𝔾 X ≫ q)
    (hgood : affineGoodQuotient 𝔾 X Q (Mod.scalarRestriction (gmHom).hom.hom X) q hq)
    (hinv : γ[𝐆, X] ≫ q = snd 𝐆 X ≫ q) : affineGoodQuotient 𝐆 X Q inferInstance q hinv := by
  have hleft := congrArg Over.Hom.left hinv
  refine affineGoodQuotient_of_sectionwise 𝐆 X Q q hleft hgood.1 hgood.2.1 fun O => ⟨?_, ?_⟩
  · let act := Mod.scalarRestriction (gmHom).hom.hom X
    exact (affineGoodQuotient_sectionwise 𝔾 X Q q (congrArg Over.Hom.left hq) hgood O).1
  · intro s hs
    have h1 : SectionsAgree (γ[𝐆, X]).left (snd 𝐆 X).left s := by
      rw [sectionsAgree_iff]
      intro A ha hb
      have h2 := congrArg ((𝐆 ⊗ X).left.presheaf.map (homOfLE ha).op) hs
      refine Eq.trans ?_ (h2.trans ?_)
      · exact ConcreteCategory.comp_apply ((γ[𝐆, X]).left.app (q.left ⁻¹ᵁ O))
          ((𝐆 ⊗ X).left.presheaf.map (homOfLE ha).op) s
      · exact (ConcreteCategory.comp_apply _ _ _).symm.trans
          (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) s)
    let act := Mod.scalarRestriction (gmHom).hom.hom X
    refine exists_app_eq_of_sectionsAgree 𝔾 q hq hgood s ?_
    refine h1.precomp ((gmHom).hom.hom ▷ X).left rfl ?_
    rw [← Over.comp_left, whiskerRight_snd]

variable [IsAlgClosed K]

/-- Let the rank-one torus act on a normal variety `V` over an algebraically closed field of
characteristic zero with an affine good quotient `q : V ⟶ Q`, `Q` separated, and let `U` be the
nonempty open set of points without a limit at the end `e`. Then `U` has a geometric quotient `Y`,
the quotient morphism is affine, and `Y` is separated over `Q`. -/
theorem exists_geometricQuotient_of_no_limit [CharZero K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (Q : Over (Spec (CommRingCat.of K))) [IsSeparated Q.hom] (q : Over.mk v ⟶ Q)
    (hq : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      act.smul ≫ q = snd 𝔾 (Over.mk v) ≫ q)
    (hgood : affineGoodQuotient 𝔾 (Over.mk v) Q
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) q hq) (e : Bool) {U : V.Opens}
    (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U)
    (hne : (U : Set V).Nonempty)
    (stable : let := action v
      ∀ (u : Kˣ) (y : closedPoints V), y.val ∈ U → (u • y).val ∈ U) :
    ∃ (Y : Scheme) (y : Y ⟶ Spec (CommRingCat.of K)) (p : Over.mk (U.ι ≫ v) ⟶ Over.mk y)
      (r : Over.mk y ⟶ Q), (quotients v normal).2.2.1 U stable y p ∧ IsAffineHom p.left ∧
      IsSeparated r.left ∧ p ≫ r = (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v) ≫ q ∧
      (∃ (actU : ModObj 𝔾 (Over.mk (U.ι ≫ v)))
        (hp : actU.smul ≫ p = snd 𝔾 (Over.mk (U.ι ≫ v)) ≫ p),
        affineGoodQuotient 𝔾 (Over.mk (U.ι ≫ v)) (Over.mk y) actU p hp ∧
        let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
        IsModHom 𝔾 (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v)) ∧
      ∀ (O : Q.left.Opens), IsAffineOpen O → ∀ (d : ℤ) (h : Γ(V, q.left ⁻¹ᵁ O)),
        (if e then 0 < d else d < 0) →
        (∀ (u : Kˣ) (hle : q.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O),
          (translation v u).hom.left.appLE _ _ hle h =
            V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) →
        V.basicOpen h ≤ U →
          ∃ D : Y.Opens, IsAffineOpen D ∧ p.left ⁻¹ᵁ D = U.ι ⁻¹ᵁ V.basicOpen h := by
  have hQs : Q.left.IsSeparated := by
    have h1 : IsSeparated (Q.hom ≫ terminal.from 𝐒) := inferInstance
    exact ⟨by rwa [Subsingleton.elim (terminal.from Q.left) (Q.hom ≫ terminal.from 𝐒)]⟩
  have hinv := invariant_of_gmToSplit q hq
  have : Nonempty U := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨⟨z, hz⟩⟩
  let actU := openAction v U stable
  have hmod := openAction_equivariant v U stable
  let iU : Over.mk (U.ι ≫ v) ⟶ Over.mk v := Over.homMk U.ι rfl
  let ω : Over.mk (U.ι ≫ v) ⟶ Q := iU ≫ q
  have hω : γ[𝐆, Over.mk (U.ι ≫ v)] ≫ ω = snd 𝐆 (Over.mk (U.ι ≫ v)) ≫ ω := by
    have h1 : γ[𝐆, Over.mk (U.ι ≫ v)] ≫ iU = 𝐆 ◁ iU ≫ γ[𝐆, Over.mk v] := hmod.smul_hom
    rw [← Category.assoc, h1, Category.assoc, hinv, whiskerLeft_snd_assoc]
  have hτ : ∀ u, (translation (U.ι ≫ v) u).hom.left ≫ U.ι = U.ι ≫ (translation v u).hom.left := by
    intro u
    have h1 : (translation (U.ι ≫ v) u).hom ≫ iU = iU ≫ (translation v u).hom := by
      rw [translation_eq, translation_eq]
      exact TauCeti.translation_hom_comp _ _
    exact congrArg Over.Hom.left h1
  have hqτ : ∀ u y, q.left ((translation v u).hom.left y) = q.left y := fun u y =>
    congrArg (fun g : V ⟶ Q.left => g y)
      (congrArg Over.Hom.left (translation_comp_of_invariant v q hinv u))
  -- the charts
  have haffq : IsAffineHom q.left := hgood.1
  have hchart : ∀ j : (Σ T : Q.left.affineOpens, {z : U.toScheme // ω.left z ∈ T.1}),
      ∃ (d : ℤ) (h : Γ(V, q.left ⁻¹ᵁ j.1.1)), (if e then 0 < d else d < 0) ∧
      (∀ (u : Kˣ) (hle : q.left ⁻¹ᵁ j.1.1 ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ j.1.1),
        (translation v u).hom.left.appLE _ _ hle h =
          V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) ∧
      U.ι j.2.1 ∈ V.basicOpen h ∧ V.basicOpen h ≤ U := by
    intro j
    refine exists_semiInvariant_of_no_limit v normal e hU (j.1.2.preimage q.left) ?_ ?_ j.2.2
      j.2.1.2
    · intro _ u y hy
      rw [translation_apply]
      change q.left ((translation v u).hom.left y.val) ∈ j.1.1
      rw [hqτ]
      exact hy
    · intro x y hxy hx
      change q.left y.val ∈ j.1.1
      rw [OrbitLimits.map_eq_of_limit v normal q hinv e hxy]
      exact hx
  let J : Type := Σ T : Q.left.affineOpens, {h : Γ(V, q.left ⁻¹ᵁ T.1) // ∃ d : ℤ,
    (if e then 0 < d else d < 0) ∧
    (∀ (u : Kˣ) (hle : q.left ⁻¹ᵁ T.1 ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ T.1),
      (translation v u).hom.left.appLE _ _ hle h =
        V.presheaf.map (homOfLE le_top).op (v.appTop (read ((u ^ d : Kˣ) : K))) * h) ∧
    V.basicOpen h ≤ U}
  let h : ∀ j : J, Γ(V, q.left ⁻¹ᵁ j.1.1) := fun j => j.2.1
  choose d hsign hweight hle using fun j : J => j.2.2
  have hcover : ∀ (T : Q.left.affineOpens) (z : U.toScheme), ω.left z ∈ T.1 →
      ∃ j : J, j.1 = T ∧ U.ι z ∈ V.basicOpen (h j) := fun T z hz => by
    obtain ⟨d', h', h1, h2, h3, h4⟩ := hchart ⟨T, ⟨z, hz⟩⟩
    exact ⟨⟨T, ⟨h', d', h1, h2, h4⟩⟩, rfl, h3⟩
  let hUj : ∀ j : J, Γ(U, ω.left ⁻¹ᵁ j.1.1) := fun j =>
    U.ι.appLE (q.left ⁻¹ᵁ j.1.1) (ω.left ⁻¹ᵁ j.1.1) le_rfl (h j)
  have hbasic : ∀ j, U.toScheme.basicOpen (hUj j) = U.ι ⁻¹ᵁ V.basicOpen (h j) := by
    intro j
    exact (Scheme.basicOpen_appLE U.ι _ _ le_rfl (h j)).trans
      (inf_eq_right.mpr (U.ι.preimage_mono (Scheme.basicOpen_le _ _)))
  have hVτ : ∀ (O : Q.left.Opens) (u : Kˣ),
      q.left ⁻¹ᵁ O ≤ (translation v u).hom.left ⁻¹ᵁ q.left ⁻¹ᵁ O := by
    intro O u y hy
    change q.left ((translation v u).hom.left y) ∈ O
    rw [hqτ]
    exact hy
  have hweightU : ∀ (j : J) (u : Kˣ) (hle' : ω.left ⁻¹ᵁ j.1.1 ≤
      (translation (U.ι ≫ v) u).hom.left ⁻¹ᵁ ω.left ⁻¹ᵁ j.1.1),
      (translation (U.ι ≫ v) u).hom.left.appLE (ω.left ⁻¹ᵁ j.1.1) (ω.left ⁻¹ᵁ j.1.1) hle' (hUj j) =
        U.toScheme.presheaf.map (homOfLE le_top).op
          ((U.ι ≫ v).appTop (read ((u ^ d j : Kˣ) : K))) * hUj j := fun j u hle' =>
    appLE_appLE_of_comp v (U.ι ≫ v) U.ι rfl le_rfl _ _ (hτ u) (hVτ _ u) hle' _ (hweight j u _)
  obtain ⟨Y, p, hp, r, hY, hpr, hsepr, hlft, hA⟩ :=
    exists_affineGoodQuotient_of_semiInvariant (gmHom).hom.hom (U.ι ≫ v) Q ω hω
      (fun j : J => j.1.1) (fun j => j.1.2) d
      (by
        intro i j
        have hi := hsign i
        have hj := hsign j
        cases e
        · exact mul_pos_of_neg_of_neg (by simpa using hi) (by simpa using hj)
        · exact mul_pos (by simpa using hi) (by simpa using hj))
      hUj hweightU
      (by
        intro j
        rw [hbasic, ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U.ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          inf_eq_right.mpr (hle j)]
        exact (j.1.2.preimage q.left).basicOpen (h j))
      (by
        intro z
        obtain ⟨T, hT, hzT, -⟩ := exists_isAffineOpen_mem_and_subset
          (show ω.left z ∈ (⊤ : Q.left.Opens) from trivial)
        obtain ⟨j, -, hj⟩ := hcover ⟨T, hT⟩ z hzT
        refine ⟨j, ?_⟩
        rw [hbasic]
        exact hj)
      (by
        intro i z hz
        obtain ⟨j, hj', hj⟩ := hcover i.1 z hz
        refine ⟨j, congrArg Subtype.val hj', ?_⟩
        rw [hbasic]
        exact hj)
  have hUi : IsIntegral (Over.mk (U.ι ≫ v)).left := inferInstanceAs (IsIntegral U.toScheme)
  have hinvY := invariant_of_gmToSplit p hp
  have hY' := affineGoodQuotient_of_gmToSplit p hp hY hinvY
  have hYi := isIntegral_of_affineGoodQuotient 𝐆 _ Y p hinvY hY'
  have hsurj : Function.Surjective p.left :=
    (affineGoodQuotient_surjective 𝐆 _ Y p (congrArg Over.Hom.left hinvY) hY').surj
  have hYs : IsSeparated Y.hom := by
    rw [← Over.w r]
    infer_instance
  have hYc : CompactSpace Y.left := by
    have h1 : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian v
    have h2 : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace v
    have h3 : IsNoetherian V := ⟨⟩
    have h4 : CompactSpace U.toScheme :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set V))
    have h5 := isCompact_range (X := U.toScheme) p.left.continuous
    rw [hsurj.range_eq] at h5
    exact ⟨h5⟩
  have hYq : QuasiCompact Y.hom := inferInstance
  obtain ⟨hquot, hfib⟩ := isQuotientMap_and_fibre_eq_orbit_of_isUnit (U.ι ≫ v) Y p hp hY (by
    intro y
    obtain ⟨z, rfl⟩ := hsurj y
    obtain ⟨T, hT, hzT, -⟩ := exists_isAffineOpen_mem_and_subset
      (show ω.left z ∈ (⊤ : Q.left.Opens) from trivial)
    obtain ⟨j, -, hj⟩ := hcover ⟨T, hT⟩ z hzT
    obtain ⟨A, hAaff, hAeq⟩ := hA j
    have hAle : p.left ⁻¹ᵁ A ≤ ω.left ⁻¹ᵁ j.1.1 := hAeq.le.trans (Scheme.basicOpen_le _ _)
    refine ⟨A, d j, U.toScheme.presheaf.map (homOfLE hAle).op (hUj j), ?_, hAaff, ?_, ?_, ?_⟩
    · change z ∈ p.left ⁻¹ᵁ A
      rw [hAeq, hbasic]
      exact hj
    · have h1 := hsign j
      rintro h0
      rw [h0] at h1
      cases e <;> simp at h1
    · rw [Scheme.basicOpen_res]
      exact le_inf le_rfl hAeq.le
    · intro u hle'
      refine appLE_restrict _ hAle ?_ hle' _ (hweightU j u ?_)
      all_goals
        intro w hw
        change q.left (U.ι ((translation (U.ι ≫ v) u).hom.left w)) ∈ j.1.1
        have h1 : U.ι ((translation (U.ι ≫ v) u).hom.left w) =
            (translation v u).hom.left (U.ι w) :=
          congrArg (fun k : U.toScheme ⟶ V => k w) (hτ u)
        rw [h1, hqτ]
        exact hw)
  refine ⟨Y.left, Y.hom, p, r, ?_, hY.1, hsepr, hpr, ⟨_, hp, hY,
    Mod.scalarRestriction_hom (gmHom).hom.hom _ _ _⟩, fun O hO d' h' h1 h2 h3 => ?_⟩
  swap
  · obtain ⟨A, hA₁, hA₂⟩ := hA ⟨⟨O, hO⟩, ⟨h', d', h1, h2, h3⟩⟩
    exact ⟨A, hA₁, hA₂.trans (hbasic _)⟩
  rw [quotients_geometric_iff]
  exact ⟨hYi, hYs, hlft, hYq, hinvY, hquot, hfib, hY'.2.2⟩

end HodgeAtoms
