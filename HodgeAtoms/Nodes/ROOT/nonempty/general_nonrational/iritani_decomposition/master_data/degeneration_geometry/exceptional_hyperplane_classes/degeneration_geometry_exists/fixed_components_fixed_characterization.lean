module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_easy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_infty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_sp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.endpoint_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.local_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.mono_factor

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Zov[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "φ[" X "," I "]" => (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X)
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)


/-- Fixed-point characterization for the deformation blowup: given the torus
action making the blowdown equivariant, a morphism is fixed by the torus if
and only if it factors uniquely through the coproduct of the infinity slice,
the strict transform of the zero slice, and the map from `Z` onto the
exceptional intersection. Away from the exceptional divisor this is the
product action on `X × ℙ¹`; on the exceptional divisor `ℙ(N ⊕ 𝒪)` the torus
scales the trivial summand. -/
@[blueprint "degeneration_fixed_components_fixed_characterization"]
theorem degenerationFixedComponents_fixedCharacterization
    (X : Over S) (Z : X.left.IdealSheafData)
    (act : ModObj T (Bl[X ⊗ PL, Cn[X,Z]]))
    (hequiv : letI := act
     letI := projectiveLineScalingProductAction X
       (projectiveLineChartAction (k := ℂ) (index := Fin 1))
     IsModHom T (φ[X ⊗ PL, Cn[X,Z]]))
    (cc : Zov[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hccφ : cc.left ≫ (Cn[X,Z]).blowUpπ =
      Z.subschemeι ≫ (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left)
    (hccker : ((Over.homMk Z.subschemeι rfl : Zov[X,Z] ⟶ X) ⊗ₘ 𝟙 PL).left.ker.strictTransform
        (Cn[X,Z]) ⊔ (Cn[X,Z]).exceptionalDivisor = cc.left.ker)
    (inf : X ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hinfφ : inf ≫ φ[X ⊗ PL, Cn[X,Z]] =
      slice[X, scalingActionEndpoint (B := S) (1 : Fin 2)])
    (sp : Bl[X,Z] ⟶ Bl[X ⊗ PL, Cn[X,Z]])
    (hspφ : sp ≫ φ[X ⊗ PL, Cn[X,Z]] =
      φ[X,Z] ≫ slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]) :
    ∀ (Q : Over S) (f : Q ⟶ Bl[X ⊗ PL, Cn[X,Z]]),
      letI := act
      f ∈ (fixedPointFunctor T (Bl[X ⊗ PL, Cn[X,Z]])).obj (Opposite.op Q) ↔
        ∃! g : Q ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z],
          g ≫ coprod.desc (coprod.desc inf sp) cc = f := by
  intro Q f
  letI := act
  constructor
  · intro hf
    have hf' : MonoidalCategory.whiskerLeft T f ≫
        ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) = snd T Q ≫ f := hf
    haveI hMc : IsClosedImmersion (coprod.desc (coprod.desc inf sp) cc).left :=
      mcIsClosedImmersion X Z cc hccφ hccker inf hinfφ sp hspφ
    have hlocal : ∀ x : Q.left, ∃ (U : Scheme.{0}) (u : U ⟶ Q.left),
        IsOpenImmersion u ∧ x ∈ Set.range u ∧
        ∃ g : U ⟶ ((X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).left,
          u ≫ f.left = g ≫ (coprod.desc (coprod.desc inf sp) cc).left := by
      obtain ⟨𝒰, h𝒰⟩ := fixedEndpointCover X Z act hequiv Q f hf'
      intro x
      obtain ⟨y, hy⟩ := 𝒰.covers x
      set Pj : Over S := Over.mk (𝒰.f (𝒰.idx x) ≫ Q.hom) with hPjdef
      set ιj : Pj ⟶ Q := Over.homMk (𝒰.f (𝒰.idx x)) rfl with hιjdef
      set fj : Pj ⟶ Bl[X ⊗ PL, Cn[X,Z]] := ιj ≫ f with hfjdef
      obtain ⟨i, gj, hgj⟩ := h𝒰 (𝒰.idx x)
      have hfjfix : MonoidalCategory.whiskerLeft T fj ≫
          ModObj.smul (M := T) (X := Bl[X ⊗ PL, Cn[X,Z]]) = snd T Pj ≫ fj := by
        rw [hfjdef, MonoidalCategory.whiskerLeft_comp, Category.assoc, hf',
          ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
      have hfjφ : fj ≫ φ[X ⊗ PL, Cn[X,Z]] =
          gj ≫ slice[X, scalingActionEndpoint (B := S) i] := hgj
      have hfjleft : (𝒰.f (𝒰.idx x)) ≫ f.left = fj.left := by
        simp [hfjdef, hιjdef]
      fin_cases i
      · -- i = 0: zero slice, use local factorization over the zero slice
        obtain ⟨U, u, huOI, huRan, gU, hgU⟩ :=
          localFactorZeroSlice X Z act hequiv cc hccφ hccker inf hinfφ sp hspφ
            Pj fj hfjfix gj (by simpa using hfjφ) y
        refine ⟨U, u ≫ 𝒰.f (𝒰.idx x), ?_, ?_, gU, ?_⟩
        · infer_instance
        · obtain ⟨y', hy'⟩ := huRan
          exact ⟨y', by rw [Scheme.Hom.comp_apply, hy', hy]⟩
        · rw [Category.assoc, hfjleft, hgU]
      · -- i = 1: infinity slice, factor through inf
        have hfac : fj = gj ≫ inf :=
          inftyFactor X Z inf hinfφ Pj gj fj (by simpa using hfjφ)
        refine ⟨Pj.left, 𝒰.f (𝒰.idx x), Scheme.Cover.map_prop 𝒰 (𝒰.idx x), ⟨y, hy⟩,
          (gj ≫ (coprod.inl ≫ coprod.inl :
            X ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z])).left, ?_⟩
        have h1 : (gj ≫ (coprod.inl ≫ coprod.inl :
              X ⟶ (X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]) ≫
            coprod.desc (coprod.desc inf sp) cc) = fj := by
          simp only [Category.assoc, coprod.inl_desc]
          exact hfac.symm
        rw [hfjleft, ← h1]
        rfl
    obtain ⟨g', hg', huniq'⟩ := monoFactorLocal
      (coprod.desc (coprod.desc inf sp) cc).left f.left hlocal
    have hover : g' ≫ ((X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).hom = Q.hom := by
      calc g' ≫ ((X ⨿ Bl[X,Z]) ⨿ Zov[X,Z]).hom
          = g' ≫ (coprod.desc (coprod.desc inf sp) cc).left ≫
              (Bl[X ⊗ PL, Cn[X,Z]]).hom := by
            rw [Over.w (coprod.desc (coprod.desc inf sp) cc)]
        _ = Q.hom := by
            rw [← Category.assoc, hg', Over.w f]
    refine ⟨Over.homMk g' hover, ?_, ?_⟩
    · apply Over.OverMorphism.ext
      show g' ≫ (coprod.desc (coprod.desc inf sp) cc).left = f.left
      exact hg'
    · intro g₁ hg₁
      apply Over.OverMorphism.ext
      show g₁.left = g'
      apply (cancel_mono (coprod.desc (coprod.desc inf sp) cc).left).mp
      have h1 : g₁.left ≫ (coprod.desc (coprod.desc inf sp) cc).left = f.left := by
        have h := congrArg CommaMorphism.left hg₁
        simpa using h
      rw [h1, hg']
  · rintro ⟨g, hg, -⟩
    exact fixedOfFactor X Z act inf sp cc Q g f hg
      (inftyFixed X Z act hequiv inf hinfφ) (spFixed X Z act hequiv sp hspφ)
      (ccFixed X Z act hequiv cc hccφ hccker)

end HodgeAtoms
