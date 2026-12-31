module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import StacksFrontier.AlgebraicGeometry.Modules.AffineSystem
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Step 3 of `HodgeAtoms.centerSectionTranslationNormalization`: descent of normalized
affine maps. Unique normalized semilinear maps between sections over nested affine opens,
compatible with a given morphism of projective bundles, glue to a sheaf map splitting the
given section map and inducing the given morphism on every affine chart. -/
@[blueprint "iritani_center_section_translation_normalization_descent"]
theorem HodgeAtoms.centerSectionTranslationNormalizationDescent
    {Z : Scheme.{0}} (G L : Z.Modules) [G.IsQuasicoherent] [L.IsQuasicoherent]
    (ℓ : ∀ U : Z.affineOpens, Γ(L, U.1))
    (hℓspan : ∀ U : Z.affineOpens,
      Submodule.span Γ(Z, U.1) {ℓ U} = ⊤)
    (hℓres : ∀ {U V : Z.affineOpens} (h : (U.1 : Z.Opens) ≤ V.1),
      L.restrictionMap h (ℓ V) = ℓ U)
    (s : L ⟶ G) (k : L.projectiveBundle ⟶ G.projectiveBundle)
    (hmix : ∀ (U V : Z.affineOpens) (h : (U.1 : Z.Opens) ≤ V.1),
      ∃! f : Γ(G, V.1) →ₛₗ[(Z.presheaf.map (homOfLE h).op).hom] Γ(L, U.1),
        f ((s.val.app (Opposite.op V.1)).hom (ℓ V)) = ℓ U ∧
        ∀ hf : Submodule.span Γ(Z, U.1) (Set.range f) = ⊤,
          affineProjectiveBundle.map
              (Z.presheaf.map (homOfLE h).op).hom f hf ≫
            colimit.ι (projectiveBundleGluingData G).functor V =
          colimit.ι (projectiveBundleGluingData L).functor U ≫ k) :
    ∃ q : G ⟶ L, s ≫ q = 𝟙 L ∧
      ∀ U : Z.affineOpens,
        ∃ hq : Submodule.span Γ(Z, U.1)
            (Set.range ((q.val.app (Opposite.op U.1)).hom)) = ⊤,
          colimit.ι (projectiveBundleGluingData L).functor U ≫ k =
            affineProjectiveBundle.map (RingHom.id Γ(Z, U.1))
              ((q.val.app (Opposite.op U.1)).hom) hq ≫
              colimit.ι (projectiveBundleGluingData G).functor U := by
  -- The diagonal ring restriction is the identity on elements.
  have hρ : ∀ (U : Z.affineOpens) (r : Γ(Z, U.1)),
      (Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom r = r := by
    intro U r
    have h1 : homOfLE (le_refl (U.1 : Z.Opens)) = 𝟙 (U.1 : Z.Opens) :=
      Subsingleton.elim _ _
    rw [h1, op_id, CategoryTheory.Functor.map_id]
    rfl
  -- Diagonal maps from `hmix`.
  have hex : ∀ U : Z.affineOpens,
      ∃ f : Γ(G, U.1) →ₛₗ[(Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom]
          Γ(L, U.1),
        f ((s.val.app (Opposite.op U.1)).hom (ℓ U)) = ℓ U ∧
        ∀ hf : Submodule.span Γ(Z, U.1) (Set.range f) = ⊤,
          affineProjectiveBundle.map
              (Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom f hf ≫
            colimit.ι (projectiveBundleGluingData G).functor U =
          colimit.ι (projectiveBundleGluingData L).functor U ≫ k :=
    fun U => (hmix U U (le_refl _)).exists
  choose f hf using hex
  -- The diagonal maps as linear maps (the diagonal ring hom is the identity).
  set φ : ∀ U : Z.affineOpens, Γ(G, U.1) →ₗ[Γ(Z, U.1)] Γ(L, U.1) := fun U =>
    { toFun := f U
      map_add' := by intro x y; exact map_add (f U) x y
      map_smul' := fun r x => by
        have hsm := LinearMap.map_smulₛₗ (f U) r x
        rw [hρ U r] at hsm
        exact hsm } with hφdef
  have hφapply : ∀ (U : Z.affineOpens) (x : Γ(G, U.1)), φ U x = f U x :=
    fun U x => rfl
  -- The range of a diagonal map spans, since it contains `ℓ U`.
  have hspanf : ∀ U : Z.affineOpens,
      Submodule.span Γ(Z, U.1) (Set.range (f U)) = ⊤ := by
    intro U
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x ∈ Submodule.span Γ(Z, U.1) {ℓ U} := by
      rw [hℓspan U]
      exact Submodule.mem_top
    refine Submodule.span_mono (s := {ℓ U}) (t := Set.range (f U)) ?_ hx
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨_, (hf U).1⟩
  have hφspan : ∀ U : Z.affineOpens,
      Submodule.span Γ(Z, U.1) (Set.range (φ U)) = ⊤ := by
    intro U
    have hrange : Set.range (φ U) = Set.range (f U) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, (hφapply U x).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, hφapply U x⟩
    rw [hrange]
    exact hspanf U
  -- Compatibility with restriction (the two candidates for `hmix U V h` agree).
  have hcompat : ∀ {U V : Z.affineOpens} (h : (U.1 : Z.Opens) ≤ V.1) (x : Γ(G, V.1)),
      f U (G.restrictionMap h x) = L.restrictionMap h (f V x) := by
    intro U V h x
    have hspanGL : Submodule.span Γ(Z, U.1) (Set.range (L.restrictionMap h)) = ⊤ :=
      Scheme.Modules.span_range_restrictionMap_eq_top L (affineOpens_isAffineOpen U)
        (affineOpens_isAffineOpen V) h
    have hspanGG : Submodule.span Γ(Z, U.1) (Set.range (G.restrictionMap h)) = ⊤ :=
      Scheme.Modules.span_range_restrictionMap_eq_top G (affineOpens_isAffineOpen U)
        (affineOpens_isAffineOpen V) h
    have hfunL : (projectiveBundleGluingData L).functor.map (homOfLE h) =
        affineProjectiveBundle.map (Z.presheaf.map (homOfLE h).op).hom
          (L.restrictionMap h) hspanGL := rfl
    have hfunG : (projectiveBundleGluingData G).functor.map (homOfLE h) =
        affineProjectiveBundle.map (Z.presheaf.map (homOfLE h).op).hom
          (G.restrictionMap h) hspanGG := rfl
    -- Candidate A: diagonal map at `V` followed by restriction of `L`.
    set A : Γ(G, V.1) →ₛₗ[(Z.presheaf.map (homOfLE h).op).hom] Γ(L, U.1) :=
      { toFun := fun y => L.restrictionMap h (f V y)
        map_add' := fun y z => by simp [map_add]
        map_smul' := fun r y => by
          show L.restrictionMap h (f V (r • y)) =
            (Z.presheaf.map (homOfLE h).op).hom r • L.restrictionMap h (f V y)
          rw [LinearMap.map_smulₛₗ (f V) r y, hρ V r,
            LinearMap.map_smulₛₗ (L.restrictionMap h) r (f V y)] } with hAdef
    -- Candidate B: restriction of `G` followed by the diagonal map at `U`.
    set B : Γ(G, V.1) →ₛₗ[(Z.presheaf.map (homOfLE h).op).hom] Γ(L, U.1) :=
      { toFun := fun y => f U (G.restrictionMap h y)
        map_add' := fun y z => by simp [map_add]
        map_smul' := fun r y => by
          show f U (G.restrictionMap h (r • y)) =
            (Z.presheaf.map (homOfLE h).op).hom r • f U (G.restrictionMap h y)
          rw [LinearMap.map_smulₛₗ (G.restrictionMap h) r y,
            LinearMap.map_smulₛₗ (f U) _ (G.restrictionMap h y), hρ U] } with hBdef
    have hnat : G.restrictionMap h ((s.val.app (Opposite.op V.1)).hom (ℓ V)) =
        (s.val.app (Opposite.op U.1)).hom (ℓ U) := by
      have hn : (s.val.app (Opposite.op U.1)).hom (L.restrictionMap h (ℓ V)) =
          G.restrictionMap h ((s.val.app (Opposite.op V.1)).hom (ℓ V)) :=
        PresheafOfModules.naturality_apply s.val (homOfLE h).op (ℓ V)
      rw [hℓres h] at hn
      exact hn.symm
    have hAprop : A ((s.val.app (Opposite.op V.1)).hom (ℓ V)) = ℓ U ∧
        ∀ hfA : Submodule.span Γ(Z, U.1) (Set.range A) = ⊤,
          affineProjectiveBundle.map (Z.presheaf.map (homOfLE h).op).hom A hfA ≫
            colimit.ι (projectiveBundleGluingData G).functor V =
          colimit.ι (projectiveBundleGluingData L).functor U ≫ k := by
      refine ⟨?_, ?_⟩
      · show L.restrictionMap h
            (f V ((s.val.app (Opposite.op V.1)).hom (ℓ V))) = ℓ U
        rw [(hf V).1, hℓres h]
      · intro hfA
        have hχ : (Z.presheaf.map (homOfLE h).op).hom =
            (Z.presheaf.map (homOfLE h).op).hom.comp
              (Z.presheaf.map (homOfLE (le_refl (V.1 : Z.Opens))).op).hom := by
          ext r
          simp only [RingHom.comp_apply, hρ V r]
        have eA := affineProjectiveBundle.map_eq_comp hχ (f V) (L.restrictionMap h) A
          (fun y => rfl) (hspanf V) hspanGL hfA
        have hw' : affineProjectiveBundle.map (Z.presheaf.map (homOfLE h).op).hom
              (L.restrictionMap h) hspanGL ≫
            colimit.ι (projectiveBundleGluingData L).functor V =
          colimit.ι (projectiveBundleGluingData L).functor U := by
          rw [← hfunL]
          exact Limits.colimit.w _ _
        exact (congrArg (· ≫ colimit.ι (projectiveBundleGluingData G).functor V) eA).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (affineProjectiveBundle.map (Z.presheaf.map (homOfLE h).op).hom
                (L.restrictionMap h) hspanGL ≫ ·) ((hf V).2 (hspanf V))).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) hw'))))
    have hBprop : B ((s.val.app (Opposite.op V.1)).hom (ℓ V)) = ℓ U ∧
        ∀ hfB : Submodule.span Γ(Z, U.1) (Set.range B) = ⊤,
          affineProjectiveBundle.map (Z.presheaf.map (homOfLE h).op).hom B hfB ≫
            colimit.ι (projectiveBundleGluingData G).functor V =
          colimit.ι (projectiveBundleGluingData L).functor U ≫ k := by
      refine ⟨?_, ?_⟩
      · show f U (G.restrictionMap h
            ((s.val.app (Opposite.op V.1)).hom (ℓ V))) = ℓ U
        rw [hnat, (hf U).1]
      · intro hfB
        have hχ : (Z.presheaf.map (homOfLE h).op).hom =
            (Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom.comp
              (Z.presheaf.map (homOfLE h).op).hom := by
          ext r
          simp only [RingHom.comp_apply, hρ U]
        have eB := affineProjectiveBundle.map_eq_comp hχ (G.restrictionMap h) (f U) B
          (fun y => rfl) hspanGG (hspanf U) hfB
        have hw' : affineProjectiveBundle.map (Z.presheaf.map (homOfLE h).op).hom
              (G.restrictionMap h) hspanGG ≫
            colimit.ι (projectiveBundleGluingData G).functor V =
          colimit.ι (projectiveBundleGluingData G).functor U := by
          rw [← hfunG]
          exact Limits.colimit.w _ _
        exact (congrArg (· ≫ colimit.ι (projectiveBundleGluingData G).functor V) eB).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (affineProjectiveBundle.map
                (Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom
                (f U) (hspanf U) ≫ ·) hw').trans ((hf U).2 (hspanf U))))
    have hAB : A = B := (hmix U V h).unique hAprop hBprop
    show B x = A x
    rw [hAB]
  -- Glue the diagonal linear maps along the basis of affine opens.
  have hbasis : TopologicalSpace.Opens.IsBasis
      (Set.range fun U : Z.affineOpens => (U.1 : Z.Opens)) :=
    Stacks.Modules.isBasis_range_affineOpens
  have hφcompat : ∀ {i j : Z.affineOpens} (fij : (i.1 : Z.Opens) ⟶ (j.1 : Z.Opens))
      (x : Γ(G, j.1)), φ i (G.val.presheaf.map fij.op x) =
        L.val.presheaf.map fij.op (φ j x) := by
    intro i j fij x
    have hle : (i.1 : Z.Opens) ≤ (j.1 : Z.Opens) := leOfHom fij
    show f i (G.restrictionMap hle x) = L.restrictionMap hle (f j x)
    exact hcompat hle x
  set q : G ⟶ L := TauCeti.SheafOfModules.homOfIsBasis hbasis φ hφcompat with hqdef
  have hqapply : ∀ (U : Z.affineOpens) (x : Γ(G, U.1)),
      (q.val.app (Opposite.op U.1)).hom x = f U x :=
    fun U x => TauCeti.SheafOfModules.homOfIsBasis_app hbasis φ hφcompat U x
  have hqφeq : ∀ U : Z.affineOpens, (q.val.app (Opposite.op U.1)).hom = φ U := by
    intro U
    ext x
    exact (hqapply U x).trans (hφapply U x).symm
  have hqspan : ∀ U : Z.affineOpens,
      Submodule.span Γ(Z, U.1) (Set.range ((q.val.app (Opposite.op U.1)).hom)) = ⊤ := by
    intro U
    rw [hqφeq U]
    exact hφspan U
  -- `s ≫ q = 𝟙 L`: both sides are linear and agree on the spanning section `ℓ U`.
  have hsq : s ≫ q = 𝟙 L := by
    apply TauCeti.SheafOfModules.hom_ext_of_isBasis hbasis
    intro U x
    have key : ∀ x : Γ(L, U.1),
        f U ((s.val.app (Opposite.op U.1)).hom x) = x := by
      intro x
      have hx : x ∈ Submodule.span Γ(Z, U.1) {ℓ U} := by
        rw [hℓspan U]
        exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy =>
        simp only [Set.mem_singleton_iff] at hy
        rw [hy]
        exact (hf U).1
      | zero =>
        exact (congrArg (f U)
          (map_zero ((s.val.app (Opposite.op U.1)).hom))).trans (map_zero (f U))
      | add y z _ _ ihy ihz =>
        exact (congrArg (f U)
          (map_add ((s.val.app (Opposite.op U.1)).hom) y z)).trans
          ((map_add (f U) _ _).trans (congrArg₂ (· + ·) ihy ihz))
      | smul a y _ ih =>
        exact (congrArg (f U)
          (map_smul ((s.val.app (Opposite.op U.1)).hom) a y)).trans
          ((LinearMap.map_smulₛₗ (f U) a _).trans
            ((congrArg (· • f U ((s.val.app (Opposite.op U.1)).hom y))
              (hρ U a)).trans (congrArg (a • ·) ih)))
    exact (hqapply U ((s.val.app (Opposite.op U.1)).hom x)).trans (key x)
  refine ⟨q, hsq, fun U => ?_⟩
  refine ⟨hqspan U, ?_⟩
  -- Chart equation: the diagonal case of `hmix`, converted from the diagonal
  -- ring hom to `RingHom.id` via `map_eq_comp` and `map_eq_id`.
  have hρidU : (Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom =
      RingHom.id Γ(Z, U.1) := by
    ext r
    exact hρ U r
  set e : Γ(L, U.1)
      →ₛₗ[(Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom] Γ(L, U.1) :=
    { toFun := fun x => x
      map_add' := fun x y => rfl
      map_smul' := fun r x => by
        show r • x = (Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom r • x
        rw [hρ U r] } with hedef
  have hespan : Submodule.span Γ(Z, U.1) (Set.range e) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    exact Submodule.subset_span ⟨y, rfl⟩
  have hχid : (Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom =
      (Z.presheaf.map (homOfLE (le_refl (U.1 : Z.Opens))).op).hom.comp
        (RingHom.id Γ(Z, U.1)) := by
    ext r
    simp
  have hmapeq := affineProjectiveBundle.map_eq_comp hχid (φ U) e (f U)
    (fun x => (hφapply U x).symm) (hφspan U) hespan (hspanf U)
  rw [affineProjectiveBundle.map_eq_id hρidU e (fun x => rfl) hespan,
    CategoryTheory.Category.id_comp] at hmapeq
  have hdiag := (hf U).2 (hspanf U)
  rw [hmapeq] at hdiag
  simp only [← hqφeq U] at hdiag
  exact hdiag.symm
