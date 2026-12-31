module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_comparison_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- Projective-bundle maps compose along any written form of the composite base map and of the
composite module map. -/
private theorem projectiveBundleMap_comp_eq {X Y Z : Scheme.{0}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (h : Z ⟶ X) (hh : g ≫ f = h) (E : X.Modules) (F : Y.Modules) (H : Z.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [H.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F) (ψ : (Scheme.Modules.pullback g).obj F ⟶ H)
    (χ : (Scheme.Modules.pullback h).obj E ⟶ H) [Epi φ] [Epi ψ] [Epi χ]
    (hχ : (Scheme.Modules.pullbackComp g f).inv.app E ≫ (Scheme.Modules.pullback g).map φ ≫ ψ =
      (Scheme.Modules.pullbackCongr hh).hom.app E ≫ χ) :
    Scheme.Modules.projectiveBundleMap g F H ψ ≫ Scheme.Modules.projectiveBundleMap f E F φ =
      Scheme.Modules.projectiveBundleMap h E H χ := by
  subst hh
  have e : (Scheme.Modules.pullbackComp g f).inv.app E ≫
      (Scheme.Modules.pullback g).map φ ≫ ψ = χ := by
    rw [hχ]
    simp [Scheme.Modules.pullbackCongr]
  subst e
  exact projectiveBundleMap_comp_pullback g f E F H φ ψ

/-- When the projective bundles of rank-one quotients project isomorphically, their inverse
projections intertwine the base map with the projective-bundle map. -/
private theorem comp_inv_projectiveBundleπ {X Y : Scheme.{0}} (f : Y ⟶ X) (E : X.Modules)
    (F : Y.Modules) [E.IsQuasicoherent] [F.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F) [Epi φ]
    [IsIso E.projectiveBundleπ] [IsIso F.projectiveBundleπ] :
    f ≫ inv E.projectiveBundleπ =
      inv F.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap f E F φ := by
  rw [← cancel_mono E.projectiveBundleπ, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    Category.assoc, Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ,
    IsIso.inv_hom_id_assoc]

/-- The equivariance of the map to `P(E)` over plain schemes: the action and projection maps are
variables, and `cmp` is the comparison of `P(q^* E)` with the base change of `P(E)`. -/
private theorem comp_projectiveBundleMap_eq_of_compatible {X Y P Q : Scheme.{0}} (π : X ⟶ Y)
    (aX qX : Q ⟶ X) (aY qY : P ⟶ Y) (Gπ : Q ⟶ P) (hjA : aX ≫ π = Gπ ≫ aY)
    (hjQ : Gπ ≫ qY = qX ≫ π) (E : Y.Modules) [E.IsQuasicoherent] (M : X.Modules)
    [M.IsQuasicoherent] [((Scheme.Modules.pullback qY).obj E).IsQuasicoherent]
    [((Scheme.Modules.pullback qX).obj M).IsQuasicoherent]
    (linE : (Scheme.Modules.pullback aY).obj E ≅ (Scheme.Modules.pullback qY).obj E)
    (lin : (Scheme.Modules.pullback aX).obj M ≅ (Scheme.Modules.pullback qX).obj M)
    (s : (Scheme.Modules.pullback π).obj E ⟶ M) [Epi s]
    (hs : ((Scheme.Modules.pullbackComp aX π).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app E ≫
          (Scheme.Modules.pullbackComp Gπ aY).inv.app E ≫
          (Scheme.Modules.pullback Gπ).map linE.hom ≫
          (Scheme.Modules.pullbackComp Gπ qY).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app E ≫
          (Scheme.Modules.pullbackComp qX π).inv.app E) ≫
          (Scheme.Modules.pullback qX).map s =
        (Scheme.Modules.pullback aX).map s ≫ lin.hom)
    [IsIso M.projectiveBundleπ]
    [IsIso ((Scheme.Modules.pullback qX).obj M).projectiveBundleπ]
    (cmp : ((Scheme.Modules.pullback qY).obj E).projectiveBundle ≅
      Limits.pullback E.projectiveBundleπ qY)
    (hcmpπ : cmp.hom ≫ Limits.pullback.snd _ _ =
      ((Scheme.Modules.pullback qY).obj E).projectiveBundleπ)
    (hcmpfst : cmp.hom ≫ Limits.pullback.fst _ _ =
      Scheme.Modules.projectiveBundleMap qY E ((Scheme.Modules.pullback qY).obj E)
        (Iso.refl _).inv)
    (f : Q ⟶ Limits.pullback E.projectiveBundleπ qY)
    (hf₁ : f ≫ Limits.pullback.fst _ _ =
      qX ≫ inv M.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap π E M s)
    (hf₂ : f ≫ Limits.pullback.snd _ _ = Gπ) :
    aX ≫ inv M.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap π E M s =
      f ≫ cmp.inv ≫ Scheme.Modules.projectiveBundleMap aY E
        ((Scheme.Modules.pullback qY).obj E) linE.hom := by
  -- the module map comparing `E` pulled back along `Gπ` with `q^* M`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Scheme.Modules.pullback Gπ).obj ((Scheme.Modules.pullback qY).obj E) ⟶
      (Scheme.Modules.pullback qX).obj M,
      ψ = (Scheme.Modules.pullbackComp Gπ qY).hom.app E ≫
        (Scheme.Modules.pullbackCongr hjQ).hom.app E ≫
        (Scheme.Modules.pullbackComp qX π).inv.app E ≫ (Scheme.Modules.pullback qX).map s :=
    ⟨_, rfl⟩
  have : Epi ψ := by
    rw [hψ]
    infer_instance
  -- the two composite module maps
  obtain ⟨χ₁, hχ₁⟩ : ∃ χ : (Scheme.Modules.pullback (qX ≫ π)).obj E ⟶
      (Scheme.Modules.pullback qX).obj M,
      χ = (Scheme.Modules.pullbackComp qX π).inv.app E ≫ (Scheme.Modules.pullback qX).map s :=
    ⟨_, rfl⟩
  obtain ⟨χ₂, hχ₂⟩ : ∃ χ : (Scheme.Modules.pullback (aX ≫ π)).obj E ⟶
      (Scheme.Modules.pullback qX).obj M,
      χ = (Scheme.Modules.pullbackComp aX π).inv.app E ≫
        (Scheme.Modules.pullback aX).map s ≫ lin.hom := ⟨_, rfl⟩
  have : Epi χ₁ := by
    rw [hχ₁]
    infer_instance
  have : Epi χ₂ := by
    rw [hχ₂]
    infer_instance
  have ha : aX ≫ inv M.projectiveBundleπ =
      inv ((Scheme.Modules.pullback qX).obj M).projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap aX M ((Scheme.Modules.pullback qX).obj M) lin.hom :=
    comp_inv_projectiveBundleπ _ _ _ _
  have hq : qX ≫ inv M.projectiveBundleπ =
      inv ((Scheme.Modules.pullback qX).obj M).projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap qX M ((Scheme.Modules.pullback qX).obj M) (𝟙 _) :=
    comp_inv_projectiveBundleπ _ _ _ _
  have c₁ : Scheme.Modules.projectiveBundleMap qX M ((Scheme.Modules.pullback qX).obj M) (𝟙 _) ≫
        Scheme.Modules.projectiveBundleMap π E M s =
      Scheme.Modules.projectiveBundleMap (qX ≫ π) E ((Scheme.Modules.pullback qX).obj M) χ₁ := by
    refine projectiveBundleMap_comp_eq qX π (qX ≫ π) rfl E M _ s (𝟙 _) χ₁ ?_
    rw [hχ₁]
    simp [Scheme.Modules.pullbackCongr]
  have c₂ : Scheme.Modules.projectiveBundleMap Gπ ((Scheme.Modules.pullback qY).obj E)
          ((Scheme.Modules.pullback qX).obj M) ψ ≫
        Scheme.Modules.projectiveBundleMap qY E ((Scheme.Modules.pullback qY).obj E)
          (Iso.refl _).inv =
      Scheme.Modules.projectiveBundleMap (qX ≫ π) E ((Scheme.Modules.pullback qX).obj M) χ₁ := by
    refine projectiveBundleMap_comp_eq Gπ qY (qX ≫ π) hjQ E _ _ (Iso.refl _).inv ψ χ₁ ?_
    rw [hχ₁, hψ, Iso.refl_inv, CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Iso.inv_hom_id_app_assoc]
  have c₃ : Scheme.Modules.projectiveBundleMap aX M ((Scheme.Modules.pullback qX).obj M) lin.hom ≫
        Scheme.Modules.projectiveBundleMap π E M s =
      Scheme.Modules.projectiveBundleMap (aX ≫ π) E ((Scheme.Modules.pullback qX).obj M) χ₂ := by
    refine projectiveBundleMap_comp_eq aX π (aX ≫ π) rfl E M _ s lin.hom χ₂ ?_
    rw [hχ₂]
    simp [Scheme.Modules.pullbackCongr]
  have c₄ : Scheme.Modules.projectiveBundleMap Gπ ((Scheme.Modules.pullback qY).obj E)
          ((Scheme.Modules.pullback qX).obj M) ψ ≫
        Scheme.Modules.projectiveBundleMap aY E ((Scheme.Modules.pullback qY).obj E) linE.hom =
      Scheme.Modules.projectiveBundleMap (aX ≫ π) E ((Scheme.Modules.pullback qX).obj M) χ₂ := by
    refine projectiveBundleMap_comp_eq Gπ aY (aX ≫ π) hjA.symm E _ _ linE.hom ψ χ₂ ?_
    rw [hχ₂, ← hs, hψ]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    simp [Scheme.Modules.pullbackCongr]
  -- the lift `f` is the section followed by the map of projective bundles induced by `ψ`
  have hfeq : f = inv ((Scheme.Modules.pullback qX).obj M).projectiveBundleπ ≫
      Scheme.Modules.projectiveBundleMap Gπ ((Scheme.Modules.pullback qY).obj E)
        ((Scheme.Modules.pullback qX).obj M) ψ ≫ cmp.hom := by
    apply Limits.pullback.hom_ext
    · rw [hf₁, Category.assoc, Category.assoc, hcmpfst, c₂, ← Category.assoc, hq,
        Category.assoc, c₁]
    · rw [hf₂, Category.assoc, Category.assoc, hcmpπ,
        Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ, IsIso.inv_hom_id_assoc]
  rw [← Category.assoc aX, ha, Category.assoc, c₃, hfeq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [c₄]

/-- **Equivariance of the evaluation map.** If `s : π^* E ⟶ M` is an epimorphism compatible with
the linearizations and `P(M) ≅ X`, then the morphism `X ⟶ P(E)` defined by `s` intertwines the
action on `X` with the action on the projective bundle of `E`. -/
theorem evaluationMap_equivariant
    {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X Y : Scheme.{0}} (pX : X ⟶ S) (pY : Y ⟶ S) [ModObj G (Over.mk pX)] [ModObj G (Over.mk pY)]
    (π : X ⟶ Y)
    (Gπ : (Over.forget S).obj (G ⊗ Over.mk pX) ⟶ (Over.forget S).obj (G ⊗ Over.mk pY))
    (hjA : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX)) ≫ π =
      Gπ ≫ (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))
    (hjQ : Gπ ≫ (Over.forget S).map (snd G (Over.mk pY)) =
      (Over.forget S).map (snd G (Over.mk pX)) ≫ π)
    (E : Y.Modules) [E.IsQuasicoherent]
    (linE : CoherentLinearizationGeneral (G := G) pY E)
    (M : X.Modules) [M.IsQuasicoherent]
    (lin : CoherentLinearizationGeneral (G := G) pX M)
    (s : (Scheme.Modules.pullback π).obj E ⟶ M) [Epi s]
    (hs : ((Scheme.Modules.pullbackComp
            ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX))) π).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app E ≫
          (Scheme.Modules.pullbackComp Gπ
            ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pY)))).inv.app E ≫
          (Scheme.Modules.pullback Gπ).map linE.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp Gπ
            ((Over.forget S).map (snd G (Over.mk pY)))).hom.app E ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app E ≫
          (Scheme.Modules.pullbackComp
            ((Over.forget S).map (snd G (Over.mk pX))) π).inv.app E) ≫
        (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pX)))).map s =
      (Scheme.Modules.pullback
          ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX)))).map s ≫
        lin.pullbackIso.hom)
    [IsIso M.projectiveBundleπ]
    (f : (Over.forget S).obj (G ⊗ Over.mk pX) ⟶
      Limits.pullback E.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk pY))))
    (hf₁ : f ≫ Limits.pullback.fst _ _ =
      (Over.forget S).map (snd G (Over.mk pX)) ≫ inv M.projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap π E M s)
    (hf₂ : f ≫ Limits.pullback.snd _ _ = Gπ) :
    (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk pX)) ≫ inv M.projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap π E M s =
      f ≫ inducedProjectiveBundleActionGeneral pY E linE := by
  obtain ⟨hqM, cmpM, hcmpM, -, -⟩ :=
    inducedProjectiveBundleActionGeneral_comparison_eq pX M lin
  obtain ⟨hqE, cmp, hcmpπ, hchart, hact⟩ :=
    inducedProjectiveBundleActionGeneral_comparison_eq pY E linE
  have hfst := chartComparison_fst ((Over.forget S).map (snd G (Over.mk pY))) E
    ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pY)))).obj E) (Iso.refl _)
    cmp hcmpπ hchart
  -- the projective bundle of `q^* M` projects isomorphically
  have : IsIso ((Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pX)))).obj
      M).projectiveBundleπ := by
    rw [← hcmpM]
    infer_instance
  rw [hact]
  exact comp_projectiveBundleMap_eq_of_compatible π _ _ _ _ Gπ hjA hjQ E M linE.pullbackIso
    lin.pullbackIso s hs cmp hcmpπ hfst f hf₁ hf₂

end HodgeAtoms
