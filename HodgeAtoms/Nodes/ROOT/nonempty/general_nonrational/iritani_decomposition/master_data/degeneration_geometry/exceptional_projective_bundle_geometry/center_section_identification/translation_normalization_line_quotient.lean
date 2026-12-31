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
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification.translation_normalization_algebra

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Line-quotient normalization: a map from the dual of `N ⊕ O_Z` to an arbitrary
target `T` whose composite with the dual second projection is an isomorphism
factors as the normalized map `[v : 1]` followed by that isomorphism, and both
maps induce spanning (surjective) maps on sections over every affine open.
Step of `HodgeAtoms.centerSectionTranslationNormalization`. -/
@[blueprint "iritani_center_section_translation_line_quotient"]
theorem HodgeAtoms.centerSectionTranslationLineQuotient
    {Z : Scheme.{0}} (N : Z.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z N)
    (T : Z.Modules)
    (q : SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ T)
    (hq : IsIso ((MonoidalClosed.pre
        (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules)).app
        (𝟙_ Z.Modules) ≫ q)) :
    ∃ v : (𝟙_ Z.Modules) ⟶ N,
      ∃ e : SheafOfModules.dual (𝟙_ Z.Modules) ≅ T,
        e.hom = (MonoidalClosed.pre
            (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules)).app
            (𝟙_ Z.Modules) ≫ q ∧
        q = (MonoidalClosed.pre
            (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
              (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules) ≫ e.hom ∧
        ∀ U : Z.affineOpens,
          Submodule.span Γ(Z, U.1)
              (Set.range (((MonoidalClosed.pre
                (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
                  (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app
                    (𝟙_ Z.Modules)).val.app (Opposite.op U.1)).hom) = ⊤ ∧
          Submodule.span Γ(Z, U.1)
              (Set.range ((q.val.app (Opposite.op U.1)).hom)) = ⊤ := by
  -- The dual of the second projection, and the given isomorphism `s ≫ q`.
  set s : SheafOfModules.dual (𝟙_ Z.Modules) ⟶
      SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules) :=
    (MonoidalClosed.pre
      (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules)).app
      (𝟙_ Z.Modules) with hsdef
  haveI : IsIso (s ≫ q) := hq
  set e : SheafOfModules.dual (𝟙_ Z.Modules) ≅ T := asIso (s ≫ q) with hedef
  have hehom : e.hom = s ≫ q := by
    rw [hedef]
    exact CategoryTheory.asIso_hom _
  -- Normalizing `q` by the inverse of `e` puts us in the algebra case.
  have hqnorm : s ≫ (q ≫ e.inv) = 𝟙 _ := by
    calc s ≫ (q ≫ e.inv) = (s ≫ q) ≫ e.inv :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = e.hom ≫ e.inv := congrArg (· ≫ e.inv) hehom.symm
      _ = 𝟙 _ := CategoryTheory.Iso.hom_inv_id e
  obtain ⟨v, hv⟩ := HodgeAtoms.centerSectionTranslationNormalizationAlgebra
    N hN (q ≫ e.inv) hqnorm
  set p : SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶
      SheafOfModules.dual (𝟙_ Z.Modules) :=
    (MonoidalClosed.pre
      (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
        (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules) with hpdef
  have hqeq : q = p ≫ e.hom := by
    calc q = (q ≫ e.inv) ≫ e.hom :=
          (((CategoryTheory.Category.assoc _ _ _).trans
            (congrArg (fun t => q ≫ t) (CategoryTheory.Iso.inv_hom_id e))).trans
            (CategoryTheory.Category.comp_id q)).symm
      _ = p ≫ e.hom := congrArg (· ≫ e.hom) hv
  -- The dual second projection is a section of `p`.
  have hsplit : s ≫ p = 𝟙 _ := by
    have h : MonoidalClosed.pre
          (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules) ≫
        MonoidalClosed.pre (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
          (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules) =
        𝟙 (ihom (𝟙_ Z.Modules)) := by
      rw [← MonoidalClosed.pre_map, biprod.lift_snd, MonoidalClosed.pre_id]
    exact NatTrans.congr_app h (𝟙_ Z.Modules)
  -- A section of `q`: the inverse of `e` followed by `s`.
  have hqsec : (e.inv ≫ s) ≫ q = 𝟙 T :=
    (CategoryTheory.Category.assoc _ _ _).trans
      ((congrArg (fun t => e.inv ≫ t) hehom.symm).trans
        (CategoryTheory.Iso.inv_hom_id e))
  -- Pointwise form of a composite of module maps on sections.
  have hpt : ∀ {A B C : Z.Modules} (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C),
      a ≫ b = c → ∀ (U : Z.affineOpens) (x : Γ(A, U.1)),
      (b.val.app (Opposite.op U.1)).hom ((a.val.app (Opposite.op U.1)).hom x) =
        (c.val.app (Opposite.op U.1)).hom x := by
    intro A B C a b c h U x
    have h2 := congrArg (fun t : A ⟶ C => ((t.val.app (Opposite.op U.1)).hom) x) h
    change (b.val.app (Opposite.op U.1)).hom ((a.val.app (Opposite.op U.1)).hom x) =
      (c.val.app (Opposite.op U.1)).hom x at h2
    exact h2
  -- A split epimorphism induces a spanning map on sections over an affine open.
  have hspan_of_section : ∀ {A B : Z.Modules} (f : A ⟶ B) (g : B ⟶ A),
      g ≫ f = 𝟙 B → ∀ (U : Z.affineOpens),
      Submodule.span Γ(Z, U.1)
        (Set.range ((f.val.app (Opposite.op U.1)).hom)) = ⊤ := by
    intro A B f g h U
    rw [Submodule.eq_top_iff']
    intro y
    apply Submodule.subset_span
    refine ⟨(g.val.app (Opposite.op U.1)).hom y, ?_⟩
    rw [hpt g f (𝟙 B) h U y]
    rfl
  refine ⟨v, e, hehom, hqeq, ?_⟩
  intro U
  exact ⟨hspan_of_section p s hsplit U, hspan_of_section q (e.inv ≫ s) hqsec U⟩
