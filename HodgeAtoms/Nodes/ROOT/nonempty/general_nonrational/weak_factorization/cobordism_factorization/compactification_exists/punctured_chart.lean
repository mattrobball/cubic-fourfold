module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.trivial_torsor_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.unit_point
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.modObjRestrict_invariantOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UniversallyInjective.SquaringMap

public section

open CategoryTheory Opposite Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The projection of a line-bundle chart minus its zero section is an affine
good quotient by the rank-one torus: for `p : P ⟶ D` invariant, an isomorphism
`e` of `P` with the affine line over `D` over `D`, whose coordinate `u` has
weight one for the action, the restriction of `p` to the basic open `D(u)` is
an affine good quotient. The section `u = 1` and the unit-point correspondence
for the torus give the shear isomorphism of `affineGoodQuotient_of_trivialTorsor`. -/
theorem affineGoodQuotient_puncturedChart {D P : Over 𝐒} [ModObj 𝐆 P]
    (p : P ⟶ D) (hp : γ[𝐆, P] ≫ p = snd 𝐆 P ≫ p)
    (e : P.left ≅ AffineSpace PUnit D.left)
    (he_over : e.hom ≫ (AffineSpace PUnit D.left ↘ D.left) = p.left)
    (hu : (γ[𝐆, P]).left.appTop
        (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))
      = (fst 𝐆 P).left.appTop
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
        * (snd 𝐆 P).left.appTop
          (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))) :
    ∃ (act0 : ModObj 𝐆 (Over.mk ((P.left.basicOpen
        (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))).ι ≫ P.hom)))
      (iY : Over.mk ((P.left.basicOpen
        (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))).ι ≫ P.hom) ⟶ P)
      (p0 : Over.mk ((P.left.basicOpen
        (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))).ι ≫ P.hom) ⟶ D)
      (hp0 : (letI := act0;
        γ[𝐆, Over.mk ((P.left.basicOpen
          (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))).ι ≫ P.hom)] ≫ p0
        = snd 𝐆 (Over.mk ((P.left.basicOpen
          (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))).ι ≫ P.hom)) ≫ p0)),
      iY.left = (P.left.basicOpen
        (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))).ι ∧ p0 = iY ≫ p ∧
      (letI := act0;
        γ[𝐆, Over.mk ((P.left.basicOpen
          (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))).ι ≫ P.hom)] ≫ iY
        = (𝐆 ◁ iY) ≫ γ[𝐆, P]) ∧
      affineGoodQuotient 𝐆 (Over.mk ((P.left.basicOpen
        (e.hom.appTop (AffineSpace.coord D.left PUnit.unit))).ι ≫ P.hom)) D act0 p0 hp0 := by
  classical
  set u : Γ(P.left, ⊤) := e.hom.appTop (AffineSpace.coord D.left PUnit.unit) with hudef
  have hχprod : rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1
        * rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1) = 1 := by
    have h := rankOneTorusCharacterOnOpen_add (𝟙 𝐆.left) ⊤ (1 : ℤ) (-1 : ℤ)
    rw [show (1 : ℤ) + (-1) = 0 from by norm_num,
      rankOneTorusCharacterOnOpen_zero] at h
    exact h.symm
  have hbasicχ : 𝐆.left.basicOpen
        (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) = ⊤ := by
    have h2 : 𝐆.left.basicOpen
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
        ⊓ 𝐆.left.basicOpen
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1)) = ⊤ := by
      rw [← Scheme.basicOpen_mul, hχprod]
      exact Scheme.basicOpen_one _
    apply eq_top_iff.mpr
    nth_rewrite 1 [← h2]
    exact inf_le_left
  have hUeq : (γ[𝐆, P]).left ⁻¹ᵁ P.left.basicOpen u
      = (snd 𝐆 P).left ⁻¹ᵁ P.left.basicOpen u := by
    calc (γ[𝐆, P]).left ⁻¹ᵁ P.left.basicOpen u
        = (𝐆 ⊗ P).left.basicOpen ((γ[𝐆, P]).left.appTop u) :=
          Scheme.preimage_basicOpen _ _
      _ = (𝐆 ⊗ P).left.basicOpen
            ((fst 𝐆 P).left.appTop
              (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
            * (snd 𝐆 P).left.appTop u) := by rw [hu]
      _ = (fst 𝐆 P).left ⁻¹ᵁ 𝐆.left.basicOpen
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
          ⊓ (snd 𝐆 P).left ⁻¹ᵁ P.left.basicOpen u := by
          rw [Scheme.basicOpen_mul, Scheme.preimage_basicOpen,
            Scheme.preimage_basicOpen]
          rfl
      _ = (snd 𝐆 P).left ⁻¹ᵁ P.left.basicOpen u := by rw [hbasicχ]; simp
  set P0 : Over 𝐒 := Over.mk ((P.left.basicOpen u).ι ≫ P.hom) with hP0def
  obtain ⟨act0, iY, hiYleft, -, hequiv⟩ := modObjRestrict_invariantOpen 𝐆 P
    (P.left.basicOpen u) (le_of_eq hUeq.symm)
  letI : ModObj 𝐆 P0 := act0
  set p0 : P0 ⟶ D := iY ≫ p with hp0def
  have hp0 : γ[𝐆, P0] ≫ p0 = snd 𝐆 P0 ≫ p0 := by
    show γ[𝐆, P0] ≫ (iY ≫ p) = snd 𝐆 P0 ≫ (iY ≫ p)
    rw [← Category.assoc, hequiv, Category.assoc, hp, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
  set hv : D.left ⟶ AffineSpace PUnit D.left :=
    AffineSpace.homOfVector (𝟙 D.left) (fun _ => 1) with hhvdef
  set σL : D.left ⟶ P.left := hv ≫ e.inv with hσLdef
  have hσu : σL.appTop u = 1 := by
    show (hv ≫ e.inv).appTop (e.hom.appTop (AffineSpace.coord D.left PUnit.unit)) = 1
    rw [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
    simp only [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
      Iso.inv_hom_id, Category.comp_id]
    simp [hhvdef]
  have hσp : σL ≫ p.left = 𝟙 D.left := by
    show (hv ≫ e.inv) ≫ p.left = 𝟙 D.left
    rw [← he_over]
    calc (hv ≫ e.inv) ≫ (e.hom ≫ (AffineSpace PUnit D.left ↘ D.left))
        = hv ≫ (e.inv ≫ (e.hom ≫ (AffineSpace PUnit D.left ↘ D.left))) := by
          simp only [Category.assoc]
      _ = hv ≫ (AffineSpace PUnit D.left ↘ D.left) := by
          rw [Iso.inv_hom_id_assoc]
      _ = 𝟙 D.left := by
          rw [hhvdef]
          exact AffineSpace.homOfVector_over _ _
  have hσL_over : σL ≫ P.hom = D.hom := by
    rw [← p.w, ← Category.assoc, hσp, Category.id_comp]
  have hpre : σL ⁻¹ᵁ P.left.basicOpen u = ⊤ := by
    rw [Scheme.preimage_basicOpen]
    show D.left.basicOpen (σL.appTop u) = ⊤
    rw [hσu]
    exact Scheme.basicOpen_one _
  have hRange : Set.range σL ⊆ Set.range (P.left.basicOpen u).ι := by
    rw [Scheme.Opens.range_ι]
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    have hx : x ∈ σL ⁻¹ᵁ P.left.basicOpen u := by
      rw [hpre]
      exact TopologicalSpace.Opens.mem_top _
    exact (Scheme.Hom.mem_preimage σL).mp hx
  set σ0L : D.left ⟶ (P.left.basicOpen u).toScheme :=
    AlgebraicGeometry.IsOpenImmersion.lift (f := (P.left.basicOpen u).ι) (g := σL)
      hRange with hσ0Ldef
  have hσ0L_fac : σ0L ≫ (P.left.basicOpen u).ι = σL :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac (P.left.basicOpen u).ι σL hRange
  set σ0 : D ⟶ P0 := Over.homMk σ0L (by
    show σ0L ≫ ((P.left.basicOpen u).ι ≫ P.hom) = D.hom
    rw [← Category.assoc, hσ0L_fac]
    exact hσL_over) with hσ0def
  have hσ0p0 : σ0 ≫ p0 = 𝟙 D := by
    apply Over.OverMorphism.ext
    show σ0L ≫ p0.left = 𝟙 D.left
    have hp0left : p0.left = (P.left.basicOpen u).ι ≫ p.left := by
      show iY.left ≫ p.left = _
      rw [hiYleft]
    rw [hp0left, ← Category.assoc, hσ0L_fac]
    exact hσp
  set θ0 : 𝐆 ⊗ D ⟶ P0 :=
    (𝐆 ◁ σ0) ≫ γ[𝐆, P0] with hθ0def
  obtain ⟨-, Φ, hΦnat, hΦχ, hΦsurj⟩ := exists_unitPoint (K := K)
  have hpoint_unique : ∀ (T : Over 𝐒) {p q : T ⟶ 𝐆},
      p.left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
        = q.left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) → p = q := by
    intro T p q h
    obtain ⟨wp, rfl⟩ := hΦsurj T p
    obtain ⟨wq, rfl⟩ := hΦsurj T q
    congr 1
    apply Units.ext
    rw [← hΦχ T wp, ← hΦχ T wq]
    exact h
  set chiUnit : Γ(𝐆.left, ⊤)ˣ := Units.mkOfMulEqOne
    (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
    (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1)) hχprod with hchiUnitdef
  have hchiUnit_val : (chiUnit : Γ(𝐆.left, ⊤))
      = rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 := rfl
  have hΦχunit : Φ 𝐆 chiUnit = 𝟙 𝐆 := by
    apply hpoint_unique
    rw [hΦχ, hchiUnit_val]
    simp
  set u0 : Γ(P0.left, ⊤) := (P.left.basicOpen u).ι.appTop u with hu0def
  have hu0unit : IsUnit u0 :=
    Stacks.AlgebraicGeometry.AffineLineInvolution.isUnit_basicOpen_appTop
      P.left u
  set u0unit : Γ(P0.left, ⊤)ˣ := hu0unit.unit with hu0unitdef
  have hu0unit_val : (u0unit : Γ(P0.left, ⊤)) = u0 := hu0unit.unit_spec
  set σP : D ⟶ P := σ0 ≫ iY with hσPdef
  have hσP_left : σP.left = σL := by
    show σ0L ≫ iY.left = σL
    rw [hiYleft]
    exact hσ0L_fac
  have hθiY : θ0 ≫ iY = (𝐆 ◁ σP) ≫ γ[𝐆, P] := by
    show ((𝐆 ◁ σ0) ≫ γ[𝐆, P0]) ≫ iY = _
    rw [Category.assoc, hequiv, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  have hθu0 : θ0.left.appTop u0
      = (fst 𝐆 D).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) := by
    calc θ0.left.appTop u0
        = (θ0 ≫ iY).left.appTop u := by
          show ((𝐆 ◁ σ0).left ≫ (γ[𝐆, P0]).left).appTop
              ((P.left.basicOpen u).ι.appTop u) = _
          rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop, ← hiYleft]
          rfl
      _ = ((𝐆 ◁ σP).left ≫ (γ[𝐆, P]).left).appTop u := by
          rw [hθiY]; rfl
      _ = (𝐆 ◁ σP).left.appTop ((γ[𝐆, P]).left.appTop u) := by
          rw [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
      _ = (𝐆 ◁ σP).left.appTop
            ((fst 𝐆 P).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
              * (snd 𝐆 P).left.appTop u) := by rw [hu]
      _ = (fst 𝐆 D).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) := by
          rw [map_mul]
          have h1 : (𝐆 ◁ σP).left.appTop
                ((fst 𝐆 P).left.appTop
                  (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1))
              = (fst 𝐆 D).left.appTop
                (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) := by
            rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop]
            show (((𝐆 ◁ σP).left ≫ (fst 𝐆 P).left)).appTop _ = _
            rw [show ((𝐆 ◁ σP).left ≫ (fst 𝐆 P).left) = (fst 𝐆 D).left from
              congrArg Over.Hom.left
                (CartesianMonoidalCategory.whiskerLeft_fst 𝐆 σP)]
          have h2 : (𝐆 ◁ σP).left.appTop ((snd 𝐆 P).left.appTop u) = 1 := by
            rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop]
            show (((𝐆 ◁ σP).left ≫ (snd 𝐆 P).left)).appTop u = 1
            rw [show ((𝐆 ◁ σP).left ≫ (snd 𝐆 P).left)
                = ((snd 𝐆 D).left ≫ σP.left) from
              congrArg Over.Hom.left
                (CartesianMonoidalCategory.whiskerLeft_snd 𝐆 σP),
              Scheme.Hom.comp_appTop, CategoryTheory.comp_apply, hσP_left, hσu]
            simp
          rw [h1, h2, mul_one]
  have hθp0 : θ0 ≫ p0 = snd 𝐆 D := by
    show ((𝐆 ◁ σ0) ≫ γ[𝐆, P0]) ≫ p0 = _
    rw [Category.assoc, hp0, ← Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, hσ0p0,
      Category.comp_id]
  set φ0 : P0 ⟶ 𝐆 ⊗ D :=
    CartesianMonoidalCategory.lift (Φ P0 u0unit) p0 with hφ0def
  have hθφ : θ0 ≫ φ0 = 𝟙 (𝐆 ⊗ D) := by
    apply CartesianMonoidalCategory.hom_ext
    · show (θ0 ≫ CartesianMonoidalCategory.lift (Φ P0 u0unit) p0) ≫ fst 𝐆 D = _
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
      have hnat := hΦnat (𝐆 ⊗ D) P0 θ0 u0unit
      rw [hnat]
      have hunits : Units.map θ0.left.appTop.hom.toMonoidHom u0unit
          = Units.map (fst 𝐆 D).left.appTop.hom.toMonoidHom chiUnit := by
        apply Units.ext
        show θ0.left.appTop (u0unit : Γ(P0.left, ⊤))
          = (fst 𝐆 D).left.appTop (chiUnit : Γ(𝐆.left, ⊤))
        rw [hu0unit_val, hchiUnit_val]
        exact hθu0
      rw [hunits, ← hΦnat (𝐆 ⊗ D) 𝐆 (fst 𝐆 D) chiUnit, hΦχunit]
      simp
    · show (θ0 ≫ CartesianMonoidalCategory.lift (Φ P0 u0unit) p0) ≫ snd 𝐆 D = _
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hθp0]
      simp
  have hφθ : φ0 ≫ θ0 = 𝟙 P0 := by
    haveI : Mono iY := by
      constructor
      intro Z g h hgh
      apply Over.OverMorphism.ext
      apply (cancel_mono ((P.left.basicOpen u).ι)).mp
      have h2 : g.left ≫ iY.left = h.left ≫ iY.left :=
        congrArg Over.Hom.left hgh
      rw [hiYleft] at h2
      exact h2
    apply (cancel_mono iY).mp
    apply Over.OverMorphism.ext
    apply (cancel_mono e.hom).mp
    apply AffineSpace.hom_ext
    · have hOver : φ0 ≫ θ0 ≫ iY ≫ p = p0 := by
        rw [← hp0def, hθp0]
        show CartesianMonoidalCategory.lift (Φ P0 u0unit) p0 ≫ snd 𝐆 D = p0
        exact CartesianMonoidalCategory.lift_snd _ _
      show (((φ0 ≫ θ0) ≫ iY).left ≫ e.hom)
          ≫ (AffineSpace PUnit D.left ↘ D.left) = _
      simp only [Category.assoc, he_over, Over.comp_left, Over.id_left,
        Category.id_comp]
      exact congrArg Over.Hom.left hOver
    · intro i
      cases i
      simp only [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply, Over.comp_left,
        Over.id_left, hiYleft, ← hudef, ← hu0def, Scheme.Hom.id_appTop,
        CategoryTheory.ConcreteCategory.id_apply]
      rw [hθu0, hφ0def]
      show (CartesianMonoidalCategory.lift (Φ P0 u0unit) p0).left.appTop
          ((fst 𝐆 D).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)) = u0
      rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
        show (CartesianMonoidalCategory.lift (Φ P0 u0unit) p0).left
            ≫ (fst 𝐆 D).left = (Φ P0 u0unit).left from
          congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst _ _),
        hΦχ, hu0unit_val]
  have hθiso : IsIso θ0 :=
    ⟨⟨φ0, hθφ, hφθ⟩⟩
  refine ⟨act0, iY, p0, hp0, hiYleft, rfl, hequiv, ?_⟩
  haveI := hθiso
  exact affineGoodQuotient_of_trivialTorsor 𝐆 P0 D p0 hp0 σ0 hσ0p0 hθiso


end HodgeAtoms
