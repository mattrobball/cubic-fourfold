module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.stable_map_universal_square_mono_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.natural.api
import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_cocycle
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.character_scalar
import HodgeAtoms.Nodes.«def».analytic_line_linearization.pullback_generator_multiple
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open scoped MonoidalCategory MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Every stable pair for a coordinate split torus admits Zariski local sections of its principal bundle over a cover indexed by points. -/
theorem zariskiSections_of_splitTorusTorsor
    (r : ℕ) (j d : ℤ) (a : EdidinGrahamStablePair (K := ℂ) r j d) :
        ∃ (O : a.pair.quotient.left → a.pair.quotient.left.Opens), (⨆ x, O x) = ⊤ ∧
          ∀ x, ∃ s : (O x).toScheme ⟶ a.pair.torsorObject.E.left,
            s ≫ a.pair.torsorObject.π.left = (O x).ι := by
  let S : Scheme.{0} := Spec (CommRingCat.of ℂ)
  let σ : Type 0 := ULift.{0} (Fin r)
  let Tgrp : Grp (Over S) := SplitTorus.groupScheme ℂ σ
  let T : Over S := Tgrp.X
  have : IsAffineHom T.hom := splitTorus_isAffineHom (K := ℂ) r
  let split : Tgrp ≅ splitTorusOver S σ := (splitTorusOverSpecIso ℂ σ).symm
  let B : Over S := a.pair.quotient
  let E : Over S := a.pair.torsorObject.E
  let π : E ⟶ B := a.pair.torsorObject.π
  let : ModObj T E := a.pair.torsorObject.act
  have hTorsor : IsFppfGTorsor (G := T) π := a.pair.torsorObject.isTorsor
  -- Coordinate description of `T`-points and its agreement with `charUnit` on basis characters.
  obtain ⟨χ, hχnat, hχaff⟩ := exists_splitTorusPoints ℂ σ
  have hχ_char : ∀ (Z : Over S) (g : Z ⟶ T) (i : σ),
      (χ Z g i).val = (charUnit split (Finsupp.single i 1) g).val := by
    intro Z g i
    refine Scheme.OpenCover.ext_elem _ _ Z.left.affineCover fun l => ?_
    obtain ⟨R, hR⟩ : ∃ R : CommRingCat.{0}, Z.left.affineCover.X l = Spec R := ⟨_, rfl⟩
    generalize Z.left.affineCover.f l = fl
    revert fl
    rw [hR]
    intro fl
    change fl.appTop.hom (χ Z g i).val =
      fl.appTop.hom (charUnit split (Finsupp.single i 1) g).val
    let : Algebra ℂ R := (Spec.preimage (fl ≫ Z.hom)).hom.toAlgebra
    have hw : fl ≫ Z.hom = ((Spec (CommRingCat.of R)).asOver S).hom :=
      (Spec.map_preimage (fl ≫ Z.hom)).symm
    let u : (Spec (CommRingCat.of R)).asOver S ⟶ Z := Over.homMk fl hw
    have hL : fl.appTop.hom (χ Z g i).val =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv
          (SplitTorus.schemePointsMulEquiv (R := ℂ) (A := R) (u ≫ g) i) := by
      have h1 := congrArg Units.val (hχnat _ Z u g i)
      exact h1.symm.trans (hχaff R (u ≫ g) i)
    have hR' : fl.appTop.hom (charUnit split (Finsupp.single i 1) g).val =
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv
          (SplitTorus.schemePointsMulEquiv (R := ℂ) (A := R) (u ≫ g) i) := by
      have h1 := (charUnit_comp_val split (Finsupp.single i 1) u g).symm
      have h2 := charUnit_affine split (Finsupp.single i 1) R
        ((Spec (CommRingCat.of R)).asOver S).hom (u ≫ g)
      have h3 := splitTorus_character_scalar_eq (K := ℂ) σ i (u ≫ g)
      have h4 := h2.trans h3
      refine h1.trans ?_
      rw [← h4]
      exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id _).symm
    exact hL.trans hR'.symm
  -- Attach a `CocycleLine` to each coordinate character `Finsupp.single i 1`.
  have hD_exists : ∀ i : σ,
      Nonempty (CocycleLine (π.left ≫ (Iso.refl B.left).hom)
        (torsorCocycle π (Iso.refl B.left) split (Finsupp.single i 1))) :=
    fun i => nonempty_torsorCocycleLine π (Iso.refl B.left) split (Finsupp.single i 1)
  let D : ∀ i : σ, CocycleLine (π.left ≫ (Iso.refl B.left).hom)
      (torsorCocycle π (Iso.refl B.left) split (Finsupp.single i 1)) :=
    fun i => Classical.choice (hD_exists i)
  let π₁ : E.left ⟶ B.left := π.left ≫ (Iso.refl B.left).hom
  have hπ₁ : π₁ = π.left := Category.comp_id π.left
  -- Pointwise construction of a Zariski local section over an open neighbourhood of `x`.
  have hpt : ∀ x : B.left,
      ∃ U : B.left.Opens, x ∈ U ∧ ∃ s : U.toScheme ⟶ E.left, s ≫ π.left = U.ι := by
    intro x
    have htriv_exists : ∀ i : σ,
        ∃ (V : B.left.Opens)
          (_ : SheafOfModules.free (R := B.left.ringCatSheaf.over V) PUnit ≅ (D i).line.obj.over V),
          x ∈ V := by
      intro i
      have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B.left (D i).line.obj :=
        (D i).line.isInvertible_iff_forall_rank_eq_one.mpr (D i).rank
      exact Scheme.Modules.exists_mem_trivialization (D i).line.obj x
    choose V t hxV using htriv_exists
    -- Intersect the finitely many trivializing opens.
    let U : B.left.Opens :=
      ⟨⋂ i : σ, (V i : Set B.left), isOpen_iInter_of_finite fun i => (V i).isOpen⟩
    have hxU : x ∈ U := Set.mem_iInter.mpr hxV
    have hUV : ∀ i : σ, U ≤ V i := fun i y hy => Set.mem_iInter.mp hy i
    let W : E.left.Opens := π.left ⁻¹ᵁ U
    have hWV : ∀ i : σ, W ≤ π₁ ⁻¹ᵁ V i := by
      intro i
      show π.left ⁻¹ᵁ U ≤ π₁ ⁻¹ᵁ V i
      rw [hπ₁]
      exact π.left.preimage_mono (hUV i)
    let pU : W.toScheme ⟶ U.toScheme := π.left ∣_ U
    have hpU_ι : pU ≫ U.ι = W.ι ≫ π.left := morphismRestrict_ι π.left U
    have hWW : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := fun z _ => z.2
    have hWtop : ∀ i : σ, (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ (π₁ ⁻¹ᵁ V i) :=
      fun i z _ => hWV i z.2
    -- Local basis sections `s i` on `V i` and their coordinates `c i` on `W`.
    let sec : ∀ i : σ, Γ((D i).line.obj, V i) :=
      fun i => Scheme.Modules.trivializationGenerator (D i).line.obj (t i)
    let c : ∀ i : σ, Γ(E.left, W) :=
      fun i => lineCoord (D i).triv (V i) W (hWV i) (sec i)
    have hc_unit : ∀ i : σ, IsUnit (c i) := by
      intro i
      obtain ⟨r₀, hr₀, -⟩ :=
        existsUnique_smul_pullbackSectionsLE_trivializationGenerator π₁ (D i).line.obj (t i)
          (hWV i) ((D i).triv.inv.app W (1 : Γ(E.left, W)))
      have happ := congrArg ((D i).triv.hom.app W) hr₀
      have hL : (D i).triv.hom.app W ((D i).triv.inv.app W (1 : Γ(E.left, W))) =
          (1 : Γ(E.left, W)) := by
        simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
          ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
          congrArg (fun φ : 𝟙_ E.left.Modules ⟶ 𝟙_ E.left.Modules => φ.app W (1 : Γ(E.left, W)))
            (D i).triv.inv_hom_id
      have hR : (D i).triv.hom.app W
            (r₀ • π₁.pullbackSectionsLE (D i).line.obj (V i) W (hWV i) (sec i)) =
          r₀ * c i := by
        rw [Scheme.Modules.Hom.app_smul, ← lineCoord_def, smul_eq_mul]
      have hmul : c i * r₀ = 1 := by
        rw [mul_comm, ← hR, ← happ, hL]
      exact ⟨Units.mkOfMulEqOne (c i) r₀ hmul, rfl⟩
    let u : σ → Γ(W.toScheme, ⊤)ˣ :=
      fun i => Units.map (W.ι.appLE W ⊤ hWW).hom.toMonoidHom (hc_unit i).unit
    -- Compatibility of `u i` with restricting `lineCoord` along any `f : Y ⟶ W.toScheme`.
    have hu_pull : ∀ (i : σ) {Y : Scheme.{0}} (f : Y ⟶ W.toScheme)
        (hfe : (⊤ : Y.Opens) ≤ (f ≫ W.ι) ⁻¹ᵁ (π₁ ⁻¹ᵁ V i)),
        ((f ≫ W.ι).appLE (π₁ ⁻¹ᵁ V i) ⊤ hfe).hom
            (lineCoord (D i).triv (V i) (π₁ ⁻¹ᵁ V i) le_rfl (sec i)) =
          f.appTop.hom (u i).val := by
      intro i Y f hfe
      have hnat_c : E.left.presheaf.map (homOfLE (hWV i)).op
            (lineCoord (D i).triv (V i) (π₁ ⁻¹ᵁ V i) le_rfl (sec i)) = c i := by
        dsimp only [c]
        rw [lineCoord_def, lineCoord_def]
        have hnat := ((D i).triv.hom.mapPresheaf.naturality_apply (homOfLE (hWV i)).op
          (π₁.pullbackSectionsLE (D i).line.obj (V i) (π₁ ⁻¹ᵁ V i) le_rfl (sec i))).symm
        simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
        refine hnat.trans ?_
        rw [Scheme.Hom.presheaf_map_pullbackSectionsLE]
      have hmap_app : (W.ι.appLE (π₁ ⁻¹ᵁ V i) ⊤ (hWtop i)).hom
            (lineCoord (D i).triv (V i) (π₁ ⁻¹ᵁ V i) le_rfl (sec i)) = (u i).val := by
        have hcomp : E.left.presheaf.map (homOfLE (hWV i)).op ≫ W.ι.appLE W ⊤ hWW =
            W.ι.appLE (π₁ ⁻¹ᵁ V i) ⊤ (hWtop i) := by
          rw [Scheme.Opens.ι_appLE, Scheme.Opens.ι_appLE, ← Functor.map_comp]
          rfl
        have h1 := ConcreteCategory.congr_hom hcomp.symm
          (lineCoord (D i).triv (V i) (π₁ ⁻¹ᵁ V i) le_rfl (sec i))
        refine h1.trans ?_
        change (W.ι.appLE W ⊤ hWW).hom
          (E.left.presheaf.map (homOfLE (hWV i)).op
            (lineCoord (D i).triv (V i) (π₁ ⁻¹ᵁ V i) le_rfl (sec i))) = _
        rw [hnat_c]
        rfl
      have happ_comp : W.ι.appLE (π₁ ⁻¹ᵁ V i) ⊤ (hWtop i) ≫ f.appLE ⊤ ⊤ f.preimage_top.ge =
          (f ≫ W.ι).appLE (π₁ ⁻¹ᵁ V i) ⊤ hfe :=
        Scheme.Hom.appLE_comp_appLE f W.ι (π₁ ⁻¹ᵁ V i) ⊤ ⊤ (hWtop i) f.preimage_top.ge
      have hfTop : f.appLE ⊤ ⊤ f.preimage_top.ge = f.appTop := by
        change f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl = f.app ⊤
        exact Scheme.Hom.appLE_eq_app f
      rw [← happ_comp, hfTop]
      change f.appTop.hom ((W.ι.appLE (π₁ ⁻¹ᵁ V i) ⊤ (hWtop i)).hom _) = _
      rw [hmap_app]
    -- Transition formula for `u i` on pairs of points over the same point of `U`.
    have hu_trans : ∀ (i : σ) {Y : Scheme.{0}} (f₁ f₂ : Y ⟶ W.toScheme)
        (hp : f₁ ≫ pU = f₂ ≫ pU)
        (he : (f₁ ≫ W.ι) ≫ π₁ = (f₂ ≫ W.ι) ≫ π₁),
        f₂.appTop.hom (u i).val =
          (torsorCocycle π (Iso.refl B.left) split (Finsupp.single i 1)
            (f₁ ≫ W.ι) (f₂ ≫ W.ι) he).val * f₁.appTop.hom (u i).val := by
      intro i Y f₁ f₂ hp he
      let q : Y ⟶ B.left := f₁ ≫ pU ≫ U.ι
      have hf₁ : (f₁ ≫ W.ι) ≫ π₁ = q := by
        dsimp [q]
        rw [Category.assoc, hπ₁, ← hpU_ι]
      have hf₂ : (f₂ ≫ W.ι) ≫ π₁ = q := he.symm.trans hf₁
      have hqV : (⊤ : Y.Opens) ≤ q ⁻¹ᵁ V i := by
        intro y _
        have hmem : q y ∈ (U : Set B.left) := by
          rw [← Scheme.Opens.range_ι]
          exact ⟨pU (f₁ y), by simp [q]⟩
        exact hUV i hmem
      have hD := (D i).compat (q := q) (f₁ ≫ W.ι) (f₂ ≫ W.ι) hf₁ hf₂
      have hs := congrArg (fun (α : (Scheme.Modules.pullback q).obj (D i).line.obj ⟶
          𝟙_ Y.Modules) => α.app ⊤ (q.pullbackSectionsLE (D i).line.obj (V i) ⊤ hqV (sec i))) hD
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, lineTrivAt_apply] at hs
      rw [Scheme.Modules.globalSectionsSmul_app_top_apply, smul_eq_mul] at hs
      have hfe₁ : (⊤ : Y.Opens) ≤ (f₁ ≫ W.ι) ⁻¹ᵁ (π₁ ⁻¹ᵁ V i) :=
        f₁.preimage_top.ge.trans (f₁.preimage_mono (hWtop i))
      have hfe₂ : (⊤ : Y.Opens) ≤ (f₂ ≫ W.ι) ⁻¹ᵁ (π₁ ⁻¹ᵁ V i) :=
        f₂.preimage_top.ge.trans (f₂.preimage_mono (hWtop i))
      have h1 := hu_pull i f₁ hfe₁
      have h2 := hu_pull i f₂ hfe₂
      rw [h1, h2] at hs
      exact hs
    -- Package `u` into a torus-valued morphism `g : E_U ⟶ T` via `exists_splitTorusPoints`.
    let EU : Over S := Over.mk (W.ι ≫ E.hom)
    let jU : EU ⟶ E := Over.homMk W.ι rfl
    let g : EU ⟶ T := (χ EU).symm u
    have hg_coord : ∀ i : σ, χ EU g i = u i := fun i => by
      dsimp [g]
      exact congrFun ((χ EU).apply_symm_apply u) i
    -- Twist the inclusion `jU` by `g⁻¹` to obtain a `pU`-invariant morphism `h : EU ⟶ E`.
    let h : EU ⟶ E := g⁻¹ • jU
    have hh_π : h.left ≫ π.left = pU ≫ U.ι := by
      have h1 : h ≫ π = jU ≫ π := by
        change (lift g⁻¹ jU ≫ γ[T, E]) ≫ π = jU ≫ π
        rw [Category.assoc, hTorsor.actOver, lift_snd_assoc]
      have h2 := congrArg CommaMorphism.left h1
      change h.left ≫ π.left = W.ι ≫ π.left at h2
      exact h2.trans hpU_ι.symm
    have hh_compat : ∀ {Y : Scheme.{0}} (f₁ f₂ : Y ⟶ W.toScheme),
        f₁ ≫ pU = f₂ ≫ pU → f₁ ≫ h.left = f₂ ≫ h.left := by
      intro Y f₁ f₂ hp
      have hEU_hom : EU.hom = pU ≫ U.ι ≫ B.hom := by
        change W.ι ≫ E.hom = pU ≫ U.ι ≫ B.hom
        rw [← Over.w π, ← Category.assoc, ← hpU_ι, Category.assoc]
      have hw₂ : f₂ ≫ EU.hom = f₁ ≫ EU.hom := by
        rw [hEU_hom, ← Category.assoc, ← hp, Category.assoc]
      let Y' : Over S := Over.mk (f₁ ≫ EU.hom)
      let F₁ : Y' ⟶ EU := Over.homMk f₁ rfl
      let F₂ : Y' ⟶ EU := Over.homMk f₂ hw₂
      have hFπ : (F₂ ≫ jU) ≫ π = (F₁ ≫ jU) ≫ π := by
        apply Over.OverMorphism.ext
        change (f₂ ≫ W.ι) ≫ π.left = (f₁ ≫ W.ι) ≫ π.left
        rw [Category.assoc, Category.assoc, ← hpU_ι, ← Category.assoc, ← Category.assoc, hp]
      let m : Y' ⟶ T := torsorDiff (G := T) π (F₁ ≫ jU) (F₂ ≫ jU) hFπ
      have hm : m • (F₁ ≫ jU) = F₂ ≫ jU := torsorDiff_smul (G := T) π (F₁ ≫ jU) (F₂ ≫ jU) hFπ
      have hg_eq : F₂ ≫ g = m * (F₁ ≫ g) := by
        apply (χ Y').injective
        funext i
        apply Units.ext
        have hL : (χ Y' (F₂ ≫ g) i).val = f₂.appTop.hom (u i).val := by
          rw [hχnat Y' EU F₂ g i, hg_coord i]
          rfl
        have hR1 : (χ Y' (m * (F₁ ≫ g)) i).val =
            (χ Y' m i).val * (χ Y' (F₁ ≫ g) i).val := by
          rw [map_mul]
          rfl
        have hR2 : (χ Y' (F₁ ≫ g) i).val = f₁.appTop.hom (u i).val := by
          rw [hχnat Y' EU F₁ g i, hg_coord i]
          rfl
        have hR3 : (χ Y' m i).val =
            (torsorCocycle π (Iso.refl B.left) split (Finsupp.single i 1)
              (f₁ ≫ W.ι) (f₂ ≫ W.ι) (by
                rw [Iso.refl_hom, Category.comp_id, Category.assoc, Category.assoc, ← hpU_ι,
                  ← Category.assoc, ← Category.assoc, hp])).val := by
          have he : (f₁ ≫ W.ι) ≫ π₁ = (f₂ ≫ W.ι) ≫ π₁ := by
            rw [hπ₁, Category.assoc, Category.assoc, ← hpU_ι, ← Category.assoc,
              ← Category.assoc, hp]
          have hval := torsorCocycle_val π (Iso.refl B.left) split (Finsupp.single i 1)
            (w := f₁ ≫ EU.hom) (f₁ ≫ W.ι) (f₂ ≫ W.ι) he
            (by rw [Category.assoc]; rfl)
            (by rw [Category.assoc]; exact hw₂) hFπ
          exact (hχ_char Y' m i).trans hval.symm
        rw [hL, hR1, hR2, hR3]
        exact hu_trans i f₁ f₂ hp _
      have hFh : F₂ ≫ h = F₁ ≫ h := by
        calc F₂ ≫ h
            = F₂ ≫ (g⁻¹ • jU) := rfl
          _ = (F₂ ≫ g⁻¹) • (F₂ ≫ jU) := ModObj.comp_smul F₂ g⁻¹ jU
          _ = (F₂ ≫ g)⁻¹ • (m • (F₁ ≫ jU)) := by rw [GrpObj.comp_inv, hm]
          _ = (m * (F₁ ≫ g))⁻¹ • (m • (F₁ ≫ jU)) := by rw [hg_eq]
          _ = ((F₁ ≫ g)⁻¹ * m⁻¹) • (m • (F₁ ≫ jU)) := by rw [mul_inv_rev]
          _ = (F₁ ≫ g)⁻¹ • (m⁻¹ • (m • (F₁ ≫ jU))) := mul_smul _ _ _
          _ = (F₁ ≫ g)⁻¹ • (F₁ ≫ jU) := by rw [inv_smul_smul]
          _ = (F₁ ≫ g⁻¹) • (F₁ ≫ jU) := by rw [GrpObj.comp_inv]
          _ = F₁ ≫ (g⁻¹ • jU) := (ModObj.comp_smul F₁ g⁻¹ jU).symm
          _ = F₁ ≫ h := rfl
      exact (congrArg CommaMorphism.left hFh).symm
    -- Descend `h.left` along the fppf cover `pU : W.toScheme ⟶ U.toScheme`.
    have hpb : IsPullback pU W.ι U.ι π.left := isPullback_morphismRestrict π.left U
    have : Flat π.left := hTorsor.isFlat
    have : Surjective π.left := hTorsor.isSurjective
    have : LocallyOfFinitePresentation π.left := hTorsor.locallyOfFinitePresentation
    have : Flat pU := MorphismProperty.of_isPullback (P := @Flat) hpb.flip inferInstance
    have : Surjective pU :=
      MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance
    have : LocallyOfFinitePresentation pU :=
      MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpb.flip inferInstance
    have hSheaf : Presieve.IsSheafFor (yoneda.obj E.left) (Presieve.singleton pU) :=
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
        (yoneda.obj E.left)).isSheafFor_of_mem_precoverage
        (Scheme.Hom.singleton_mem_fppfPrecoverage pU)
    obtain ⟨s, hs, -⟩ := (Presieve.isSheafFor_singleton.mp hSheaf) h.left
      (fun f₁ f₂ hp => hh_compat f₁ f₂ hp)
    have : Epi pU := Flat.epi_of_flat_of_surjective pU
    have hsπ : s ≫ π.left = U.ι := by
      apply (cancel_epi pU).mp
      rw [← Category.assoc]
      exact (congrArg (· ≫ π.left) hs).trans hh_π
    exact ⟨U, hxU, s, hsπ⟩
  choose O hmem hs using hpt
  exact ⟨O, eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hmem x⟩, hs⟩

end HodgeAtoms
