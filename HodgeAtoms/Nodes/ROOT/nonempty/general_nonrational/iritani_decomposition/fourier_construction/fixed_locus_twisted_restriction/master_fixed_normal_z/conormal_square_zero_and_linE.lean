module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

set_option backward.isDefEq.respectTransparency false in
/-- If the right vertical morphism of a conormal square factors through the bottom closed
immersion `i`, the induced conormal square map is zero. -/
theorem conormalSquareMap_eq_zero_of_factor_right {Z Z' X : Scheme.{0}}
    (i : Z ⟶ X) [IsClosedImmersion i]
    (s₀ : Z ⟶ Z') [IsClosedImmersion s₀]
    (p₁ : Z' ⟶ Z)
    (c : s₀ ≫ (p₁ ≫ i) = 𝟙 Z ≫ i) :
    Stack.conormalSquareMap c = 0 := by
  obtain ⟨Φ, hΦι, hsq⟩ := Stack.conormalSquareMap_spec c
  have hzero_i : (pback i).map i.ker.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso i).hom = 0 := by
    refine Scheme.Modules.pullback_hom_ext fun U m => ?_
    change ((Scheme.Modules.pullbackObjUnitIso i).hom.app (i ⁻¹ᵁ U))
      (((pback i).map i.ker.sheafι).app (i ⁻¹ᵁ U) (i.pullbackSections i.ker.sheaf U m)) = 0
    rw [Scheme.Hom.pullbackSections_naturality]
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε i U (i.ker.sheafι.app U m)
    simp only [Scheme.Modules.sectionsFunctor_ε] at hε
    change ((Scheme.Modules.pullbackObjUnitIso i).hom.app (i ⁻¹ᵁ U))
        (i.pullbackSections (𝟙_ X.Modules) U (i.ker.sheafι.app U m)) =
      (i.app U).hom (i.ker.sheafι.app U m) at hε
    change ((Scheme.Modules.pullbackObjUnitIso i).hom.app (i ⁻¹ᵁ U))
      (i.pullbackSections (𝟙_ X.Modules) U (i.ker.sheafι.app U m)) = 0
    rw [hε]
    have hfg : ∀ {f g : Z ⟶ X} (h : f = g),
        (f.app U).hom (i.ker.sheafι.app U m) =
          (Z.presheaf.map (eqToHom (by subst h; rfl)).op).hom
            ((g.app U).hom (i.ker.sheafι.app U m)) := by
      rintro f _ rfl; simp
    rw [hfg i.toImage_imageι.symm]
    have hca : ((i.toImage ≫ i.ker.subschemeι).app U).hom (i.ker.sheafι.app U m) =
        (i.toImage.app (i.ker.subschemeι ⁻¹ᵁ U)).hom
          ((i.ker.subschemeι.app U).hom (i.ker.sheafι.app U m)) :=
      congrArg (fun ψ : Γ(X, U) ⟶ Γ(Z, _) => ψ.hom (i.ker.sheafι.app U m))
        (Scheme.Hom.comp_app i.toImage i.ker.subschemeι U)
    rw [hca, i.ker.subschemeι_app_sheafι_app, map_zero, map_zero]
  have hΦ : Φ = 0 := by
    apply (cancel_mono s₀.ker.sheafι).mp
    have hnat := (Scheme.Modules.pullbackComp p₁ i).inv.naturality i.ker.sheafι
    change (pback (p₁ ≫ i)).map i.ker.sheafι ≫
        (Scheme.Modules.pullbackComp p₁ i).inv.app (𝟙_ X.Modules) =
      (Scheme.Modules.pullbackComp p₁ i).inv.app i.ker.sheaf ≫
        (pback p₁).map ((pback i).map i.ker.sheafι) at hnat
    have hunit := Scheme.Modules.pullbackObjUnitIso_comp p₁ i
    rw [hΦι, zero_comp, ← hunit, ← Category.assoc, hnat, Category.assoc,
      ← Functor.map_comp_assoc, hzero_i, CategoryTheory.Functor.map_zero, zero_comp, comp_zero]
  have hz1 : (pback s₀).map Φ = 0 := by rw [hΦ]; exact CategoryTheory.Functor.map_zero (pback s₀) _ _
  rw [hsq, hz1, zero_comp, comp_zero, comp_zero, comp_zero, comp_zero]

/-- Projecting a biproduct linearization `linE` onto the `N` and `O` summands yields the
corresponding equivariance identities for the two projections of an inclusion `B ⟶ θ^* (N ⊞ O)`. -/
theorem linE_proj_equivariance {Z D TD : Scheme.{0}}
    (θ : D ⟶ Z) (aD qD : TD ⟶ D) (hbase : aD ≫ θ = qD ≫ θ)
    (N O : Z.Modules) (B : D.Modules)
    (inclusion : B ⟶ (pback θ).obj (N ⊞ O))
    (linB : (pback aD).obj B ⟶ (pback qD).obj B)
    (linE : (pback aD).obj ((pback θ).obj (N ⊞ O)) ⟶ (pback qD).obj ((pback θ).obj (N ⊞ O)))
    (w : Γ(TD, ⊤))
    (hincl : (pback aD).map inclusion ≫ linE = linB ≫ (pback qD).map inclusion)
    (hN : (pback aD).map ((pback θ).map (biprod.inl : N ⟶ N ⊞ O)) ≫ linE =
      ((Scheme.Modules.pullbackComp aD θ).hom.app N ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app N ≫
        (Scheme.Modules.pullbackComp qD θ).inv.app N) ≫
      (pback qD).map ((pback θ).map (biprod.inl : N ⟶ N ⊞ O)))
    (hO : (pback aD).map ((pback θ).map (biprod.inr : O ⟶ N ⊞ O)) ≫ linE =
      ((Scheme.Modules.pullbackComp aD θ).hom.app O ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app O ≫
        (Scheme.Modules.pullbackComp qD θ).inv.app O) ≫
      globalSectionsSmul ((pback qD).obj ((pback θ).obj O)) w ≫
      (pback qD).map ((pback θ).map (biprod.inr : O ⟶ N ⊞ O))) :
    let compare (F : Z.Modules) :
        (pback aD).obj ((pback θ).obj F) ⟶ (pback qD).obj ((pback θ).obj F) :=
      (Scheme.Modules.pullbackComp aD θ).hom.app F ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app F ≫
        (Scheme.Modules.pullbackComp qD θ).inv.app F
    linB ≫ (pback qD).map (inclusion ≫ (pback θ).map biprod.fst) =
      (pback aD).map (inclusion ≫ (pback θ).map biprod.fst) ≫ compare N ∧
    linB ≫ (pback qD).map (inclusion ≫ (pback θ).map biprod.snd) =
      (pback aD).map (inclusion ≫ (pback θ).map biprod.snd) ≫ compare O ≫
        globalSectionsSmul ((pback qD).obj ((pback θ).obj O)) w := by
  intro compare
  let inl : N ⟶ N ⊞ O := biprod.inl
  let inr : O ⟶ N ⊞ O := biprod.inr
  let fst : N ⊞ O ⟶ N := biprod.fst
  let snd : N ⊞ O ⟶ O := biprod.snd
  have htot : (pback aD).map ((pback θ).map fst) ≫ (pback aD).map ((pback θ).map inl) +
      (pback aD).map ((pback θ).map snd) ≫ (pback aD).map ((pback θ).map inr) =
      𝟙 ((pback aD).obj ((pback θ).obj (N ⊞ O))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_add, ← Functor.map_add]
    change (pback aD).map ((pback θ).map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr)) = _
    rw [biprod.total, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hlinE_fst : linE ≫ (pback qD).map ((pback θ).map fst) =
      (pback aD).map ((pback θ).map fst) ≫ compare N := by
    calc linE ≫ (pback qD).map ((pback θ).map fst)
        = (𝟙 _) ≫ linE ≫ (pback qD).map ((pback θ).map fst) := (Category.id_comp _).symm
      _ = ((pback aD).map ((pback θ).map fst) ≫ (pback aD).map ((pback θ).map inl) +
            (pback aD).map ((pback θ).map snd) ≫ (pback aD).map ((pback θ).map inr)) ≫
            linE ≫ (pback qD).map ((pback θ).map fst) := by rw [htot]
      _ = (pback aD).map ((pback θ).map fst) ≫
            ((pback aD).map ((pback θ).map inl) ≫ linE) ≫
              (pback qD).map ((pback θ).map fst) +
          (pback aD).map ((pback θ).map snd) ≫
            ((pback aD).map ((pback θ).map inr) ≫ linE) ≫
              (pback qD).map ((pback θ).map fst) := by
          rw [Preadditive.add_comp]
          simp only [Category.assoc]
      _ = (pback aD).map ((pback θ).map fst) ≫ compare N ≫
            (pback qD).map ((pback θ).map (inl ≫ fst)) +
          (pback aD).map ((pback θ).map snd) ≫ compare O ≫
            globalSectionsSmul _ w ≫ (pback qD).map ((pback θ).map (inr ≫ fst)) := by
          rw [hN, hO]
          dsimp only [compare, inl, inr, fst, snd]
          simp only [Category.assoc, Functor.map_comp]
      _ = (pback aD).map ((pback θ).map fst) ≫ compare N := by
          have h1 : inl ≫ fst = 𝟙 N := biprod.inl_fst
          have h2 : inr ≫ fst = 0 := biprod.inr_fst
          rw [h1, h2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero,
            Category.comp_id, comp_zero, comp_zero, comp_zero, add_zero]
  have hlinE_snd : linE ≫ (pback qD).map ((pback θ).map snd) =
      (pback aD).map ((pback θ).map snd) ≫ compare O ≫
        globalSectionsSmul ((pback qD).obj ((pback θ).obj O)) w := by
    calc linE ≫ (pback qD).map ((pback θ).map snd)
        = (𝟙 _) ≫ linE ≫ (pback qD).map ((pback θ).map snd) := (Category.id_comp _).symm
      _ = ((pback aD).map ((pback θ).map fst) ≫ (pback aD).map ((pback θ).map inl) +
            (pback aD).map ((pback θ).map snd) ≫ (pback aD).map ((pback θ).map inr)) ≫
            linE ≫ (pback qD).map ((pback θ).map snd) := by rw [htot]
      _ = (pback aD).map ((pback θ).map fst) ≫
            ((pback aD).map ((pback θ).map inl) ≫ linE) ≫
              (pback qD).map ((pback θ).map snd) +
          (pback aD).map ((pback θ).map snd) ≫
            ((pback aD).map ((pback θ).map inr) ≫ linE) ≫
              (pback qD).map ((pback θ).map snd) := by
          rw [Preadditive.add_comp]
          simp only [Category.assoc]
      _ = (pback aD).map ((pback θ).map fst) ≫ compare N ≫
            (pback qD).map ((pback θ).map (inl ≫ snd)) +
          (pback aD).map ((pback θ).map snd) ≫ compare O ≫
            globalSectionsSmul _ w ≫ (pback qD).map ((pback θ).map (inr ≫ snd)) := by
          rw [hN, hO]
          dsimp only [compare, inl, inr, fst, snd]
          simp only [Category.assoc, Functor.map_comp]
      _ = (pback aD).map ((pback θ).map snd) ≫ compare O ≫
            globalSectionsSmul _ w := by
          have h1 : inl ≫ snd = 0 := biprod.inl_snd
          have h2 : inr ≫ snd = 𝟙 O := biprod.inr_snd
          rw [h1, h2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_zero, CategoryTheory.Functor.map_zero,
            Category.comp_id, comp_zero, comp_zero, zero_add]
  refine ⟨?_, ?_⟩
  · rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← hincl, Category.assoc, hlinE_fst,
      Category.assoc]
  · rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← hincl, Category.assoc, hlinE_snd]
    simp only [Category.assoc]
    rfl

end HodgeAtoms
