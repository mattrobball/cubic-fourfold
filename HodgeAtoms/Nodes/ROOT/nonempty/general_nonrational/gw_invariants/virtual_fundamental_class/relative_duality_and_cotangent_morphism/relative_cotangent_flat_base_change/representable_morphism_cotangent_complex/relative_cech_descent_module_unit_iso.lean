module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import Mathlib.CategoryTheory.Sites.LocallyBijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v w

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

/-- Evaluate a transposed direct-image section on a generating lift. The two
restrictions agree there, so a split fork on sections gives a local inverse. -/
private theorem isIso_of_split_lift_evaluation
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type u)]
    {L : Sheaf J (Type u) ⥤ Sheaf K (Type u)}
    {R : Sheaf K (Type u) ⥤ Sheaf J (Type u)} (adj : L ⊣ R)
    {A : Sheaf J (Type u)} {B : Sheaf K (Type u)}
    (η : A ⟶ R.obj B) (P : C → Dᵒᵖ ⥤ Type u)
    (e : ∀ W, (L.obj ((presheafToSheaf J (Type u)).obj (yoneda.obj W))).obj ≅ P W) :
    let tr := fun W => ((adj.homEquiv ((presheafToSheaf J (Type u)).obj (yoneda.obj W)) B).trans
      (((sheafificationAdjunction J (Type u)).homEquiv (yoneda.obj W) (R.obj B)).trans
        yonedaEquiv)).symm
    let family := fun W (z : (R.obj B).obj.obj (op W)) => (e W).inv ≫ (tr W z).hom
    (∀ V, ∃ T : Sieve V, T ∈ J V ∧ ∀ ⦃W⦄ (j : W ⟶ V), T j →
      ∃ (U E : D) (p : (P W).obj (op U)) (d₀ d₁ : E ⟶ U),
        (∀ (Y : D) (l : (P W).obj (op Y)), ∃ k : Y ⟶ U, (P W).map k.op p = l) ∧
        (P W).map d₀.op p = (P W).map d₁.op p ∧
        (let pb := fun x : A.obj.obj (op W) => (family W (η.hom.app (op W) x)).app (op U) p
         ∃ (s : B.obj.obj (op U) → A.obj.obj (op W))
           (r : B.obj.obj (op E) → B.obj.obj (op U)),
           (∀ x, s (pb x) = x) ∧
           (∀ y, r (B.obj.map d₀.op y) = y) ∧
           (∀ y, r (B.obj.map d₁.op y) = pb (s y)))) →
      IsIso η := by
  intro tr family h
  have hlocal (V : C) : ∃ T : Sieve V, T ∈ J V ∧
      ∀ ⦃W⦄ (j : W ⟶ V), T j → Function.Bijective (η.hom.app (op W)) := by
    obtain ⟨T, hT, hW⟩ := h V
    refine ⟨T, hT, ?_⟩
    intro W j hj
    obtain ⟨U, E, p, d₀, d₁, hfac, hedge, s, r, hs, hr₀, hr₁⟩ := hW j hj
    let ev := fun z : (R.obj B).obj.obj (op W) => (family W z).app (op U) p
    -- A family is determined by its value at p since every lift factors through it.
    have hev : Function.Injective ev := by
      intro z z' hz
      apply (tr W).injective
      apply ObjectProperty.hom_ext
      apply (cancel_epi (e W).inv).mp
      change family W z = family W z'
      ext Y l
      obtain ⟨k, hk⟩ := hfac Y.unop l
      rw [← hk]
      exact ((family W z).naturality_apply k.op p).trans
        ((congrArg (B.obj.map k.op) hz).trans ((family W z').naturality_apply k.op p).symm)
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact (hs x).symm.trans ((congrArg (fun z => s (ev z)) hxy).trans (hs y))
    · intro z
      -- Matching on the overlap, evaluated on the graph of the section.
      have hm : B.obj.map d₀.op (ev z) = B.obj.map d₁.op (ev z) :=
        ((family W z).naturality_apply d₀.op p).symm.trans
          ((congrArg ((family W z).app (op E)) hedge).trans
            ((family W z).naturality_apply d₁.op p))
      exact ⟨s (ev z), hev ((hr₁ (ev z)).symm.trans
        ((congrArg r hm.symm).trans (hr₀ (ev z))))⟩
  refine (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨?_, ?_⟩
  · change Presheaf.IsLocallyInjective J η.hom
    constructor
    intro V x y hxy
    obtain ⟨T, hT, hW⟩ := hlocal V.unop
    refine J.superset_covering ?_ hT
    intro W j hj
    exact (hW j hj).injective ((η.hom.naturality_apply j.op x).trans
      ((congrArg ((R.obj B).obj.map j.op) hxy).trans (η.hom.naturality_apply j.op y).symm))
  · change Presheaf.IsLocallySurjective J η.hom
    constructor
    intro V z
    obtain ⟨T, hT, hW⟩ := hlocal V
    refine J.superset_covering ?_ hT
    intro W j hj
    exact (hW j hj).surjective ((R.obj B).obj.map j.op z)

/-- Apply the split lift criterion after identifying the underlying sheaf of a
module direct image, and reflect the resulting isomorphism on modules. -/
private theorem moduleUnit_of_split_lift_evaluation
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type u)]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (O : Sheaf J CommRingCat.{u}) (R : Sheaf K CommRingCat.{u})
    (ε : CategoryTheory.Sheaf.RingedToposMorphism O R) (P : C → Dᵒᵖ ⥤ Type u)
    {Z : Type v} [Category.{w} Z] (base : C → Z) (chart : D → Z) (deg : D → ℕ)
    (proj : ∀ W U, (P W).obj (op U) → (chart U ⟶ base W))
    (map : ∀ U E, (E ⟶ U) → (chart E ⟶ chart U))
    (hlocal : ∀ V, ∃ T : Sieve V, T ∈ J V ∧ ∀ ⦃W⦄ (j : W ⟶ V), T j →
      ∃ (U E : D) (p : (P W).obj (op U)) (d₀ d₁ : E ⟶ U) (σ : base W ⟶ chart U),
        deg U = 0 ∧ deg E = 1 ∧
        (∀ (Y : D) (l : (P W).obj (op Y)), ∃ k : Y ⟶ U, (P W).map k.op p = l) ∧
        (P W).map d₀.op p = (P W).map d₁.op p ∧
        IsPullback (map U E d₀) (map U E d₁) (proj W U p) (proj W U p) ∧
        σ ≫ proj W U p = 𝟙 (base W))
    (hs : ∃ e : ∀ W, (ε.geometric.L.obj
        ((presheafToSheaf J (Type u)).obj (yoneda.obj W))).obj ≅ P W,
      ∀ (M : SheafOfModules.{u} (ringCatSheaf O)) (W : C) (U E : D)
        (p : (P W).obj (op U)) (d₀ d₁ : E ⟶ U) (σ : base W ⟶ chart U) (g : chart U ⟶ chart E),
        (P W).map d₀.op p = (P W).map d₁.op p →
        σ ≫ proj W U p = 𝟙 (base W) →
        g ≫ map U E d₀ = 𝟙 (chart U) →
        g ≫ map U E d₁ = proj W U p ≫ σ →
          let N := (modulePullback O R ε).obj M
          let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙ sheafCompose J (forget AddCommGrpCat.{u})
          let B := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose K (forget AddCommGrpCat.{u})).obj N
          let μ := (modulePullbackDirectImageAdjunction O R ε).unit.app M
          let h := Functor.congr_obj (moduleDirectImage_comp_underlying (R := O) (S := R) ε) N
          let η := F.map μ ≫ eqToHom h
          let tr := ((ε.geometric.adj.homEquiv
            ((presheafToSheaf J (Type u)).obj (yoneda.obj W)) B).trans
            (((sheafificationAdjunction J (Type u)).homEquiv
              (yoneda.obj W) (ε.geometric.R.obj B)).trans yonedaEquiv)).symm
          let pb := fun x : (F.obj M).obj.obj (op W) =>
            ((e W).inv ≫ (tr (η.hom.app (op W) x)).hom).app (op U) p
          ∃ (s : B.obj.obj (op U) → (F.obj M).obj.obj (op W))
            (r : B.obj.obj (op E) → B.obj.obj (op U)),
            (∀ x, s (pb x) = x) ∧
            (∀ y, r (B.obj.map d₀.op y) = y) ∧
            (∀ y, r (B.obj.map d₁.op y) = pb (s y))) :
      ∀ M : SheafOfModules.{u} (ringCatSheaf O),
        IsIso ((modulePullbackDirectImageAdjunction O R ε).unit.app M) := by
  obtain ⟨e, hsplit⟩ := hs
  intro M
  let N := (modulePullback O R ε).obj M
  let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙ sheafCompose J (forget AddCommGrpCat.{u})
  let B := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose K (forget AddCommGrpCat.{u})).obj N
  let μ := (modulePullbackDirectImageAdjunction O R ε).unit.app M
  let h := Functor.congr_obj (moduleDirectImage_comp_underlying (R := O) (S := R) ε) N
  have : IsIso (F.map μ ≫ eqToHom h) := by
    refine isIso_of_split_lift_evaluation ε.geometric.adj (A := F.obj M) (B := B)
      (F.map μ ≫ eqToHom h) P e ?_
    intro V
    obtain ⟨T, hT, hW⟩ := hlocal V
    refine ⟨T, hT, ?_⟩
    intro W j hj
    obtain ⟨U, E, p, d₀, d₁, σ, -, -, hfac, hedge, hpb, hσ⟩ := hW j hj
    -- The graph (id, σp) lies in the actual fibre product U ×_W U.
    have hw : 𝟙 (chart U) ≫ proj W U p = (proj W U p ≫ σ) ≫ proj W U p := by
      rw [Category.id_comp, Category.assoc, hσ, Category.comp_id]
    exact ⟨U, E, p, d₀, d₁, hfac, hedge,
      hsplit M W U E p d₀ d₁ σ (hpb.lift _ _ hw) hedge hσ
        (hpb.lift_fst _ _ hw) (hpb.lift_snd _ _ hw)⟩
  have : IsIso (F.map μ) := IsIso.of_isIso_comp_right (F.map μ) (eqToHom h)
  exact isIso_of_reflects_iso μ F

/-- Degree-zero descent along the smooth Čech augmentation: the unit of the ordinary
module adjunction (pullback along the augmentation left adjoint to the direct image)
is invertible at every module sheaf on the small étale topos of `X`. -/
@[blueprint "relative_cech_descent_module_unit_iso"]
theorem relativeCechDescentModuleUnitIso
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))),
      IsIso ((modulePullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε).unit.app
        M) := by
  exact moduleUnit_of_split_lift_evaluation (SmallRing X) (TotalRing X hS f hf a)
    (relativeCotangentAugmentation hS f hf a hX) (relativeCechEtalePullbackRepresentable hS f hf a)
    (Z := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u})
    (fun W => W.V) (fun U => U.obj.left) (fun U => U.obj.right.unop.len)
    (fun W U (p : relativeCechEtaleLift hS f hf a U W) => p.liftedMap)
    (fun _ _ d => d.hom.left)
    (relativeCechSplitLifts hS f hf a hX)
    (relativeCechSplitPullbackSections hS f hf a hX)

end HodgeAtoms.Stack
