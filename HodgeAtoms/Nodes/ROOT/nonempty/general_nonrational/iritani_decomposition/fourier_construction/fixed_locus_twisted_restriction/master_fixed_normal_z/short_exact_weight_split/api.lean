module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.short_exact_weight_split
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization.api
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_local_cone
import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry Scheme.Modules
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
local notation "χℂ[" b "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))

/-- If the conormal sheaf of a fixed closed subvariety fits into a locally split short exact
sequence `0 → C₁ → C_{F/Y} → C₂ → 0` of finite locally free sheaves on which the inverse
equivariant conormal comparison acts by `χ[-1]` on `C₁` and induces `χ[1]` on `C₂`, then the
normal bundle of `F` in `Y` has normal weight decomposition with weights `-1` (summand `C₂^∨`)
and `1` (summand `C₁^∨`). -/
theorem normalWeightDecomposition_of_conormalShortExact
    (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] :
    letI : ModObj (T).X (Over.mk F.over.hom) := ModObj.trivialAction (T).X (Over.mk F.over.hom)
    letI : ModObj (T).X (Over.mk Y.over.hom) := inferInstanceAs (ModObj (T).X Y.over)
    letI : Flat (T).X.hom := by
      rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
      exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
    let i' : Over.mk F.over.hom ⟶ Over.mk Y.over.hom := i
    let q := (snd (T).X (Over.mk F.over.hom)).left
    ∀ [IsModHom (T).X i']
      (C₁ C₂ : FiniteLocallyFreeSheaf F.scheme)
      (hC : Scheme.Modules.isFiniteLocallyFree F.scheme i'.left.conormal.obj)
      (α : C₁.obj ⟶ i'.left.conormal.obj) (β : i'.left.conormal.obj ⟶ C₂.obj)
      (w : α ≫ β = 0),
      (ShortComplex.mk α β w).ShortExact →
      (∀ x : F.scheme, ∃ U : F.scheme.Opens, x ∈ U ∧
        ∃ r : (SheafOfModules.overFunctor F.scheme.ringCatSheaf U).obj i'.left.conormal.obj ⟶
          (SheafOfModules.overFunctor F.scheme.ringCatSheaf U).obj C₁.obj,
          (SheafOfModules.overFunctor F.scheme.ringCatSheaf U).map α ≫ r = 𝟙 _) →
      (Scheme.Modules.pullback q).map α ≫ (equivariantConormalPullbackIso (G := (T).X) i').inv =
        globalSectionsSmul ((Scheme.Modules.pullback q).obj C₁.obj)
          ((fst (T).X (Over.mk F.over.hom)).left.appTop χℂ[-1]) ≫
          (Scheme.Modules.pullback q).map α →
      (equivariantConormalPullbackIso (G := (T).X) i').inv ≫ (Scheme.Modules.pullback q).map β =
        (Scheme.Modules.pullback q).map β ≫
          globalSectionsSmul ((Scheme.Modules.pullback q).obj C₂.obj)
            ((fst (T).X (Over.mk F.over.hom)).left.appTop χℂ[1]) →
      IsNormalWeightDecomposition Y F i {-1, 1}
        (fun a => if a.1 = -1 then C₂.dual else C₁.dual) := by
  let : ModObj (T).X (Over.mk F.over.hom) := ModObj.trivialAction (T).X (Over.mk F.over.hom)
  let : ModObj (T).X (Over.mk Y.over.hom) := inferInstanceAs (ModObj (T).X Y.over)
  let : Flat (T).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  let : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
  intro i' q hi C₁ C₂ hC α β w hSE hsplit hα hβ
  refine ⟨inferInstance, hi, hC, ?_⟩
  let C : FiniteLocallyFreeSheaf F.scheme := ⟨i'.left.conormal.obj, hC⟩
  let βf : C ⟶ C₂ := ObjectProperty.homMk β
  let αf : C₁ ⟶ C := ObjectProperty.homMk α
  let βd : C₂.dual.obj ⟶ C.dual.obj := (pre βf.hom).app (𝟙_ F.scheme.Modules)
  let αd : C.dual.obj ⟶ C₁.dual.obj := (pre αf.hom).app (𝟙_ F.scheme.Modules)
  let s_pos := (fst (T).X (Over.mk F.over.hom)).left.appTop χℂ[1]
  let s_neg := (fst (T).X (Over.mk F.over.hom)).left.appTop χℂ[-1]
  let L := equivariantNormalLinearization (G := (T).X) i' hC
  let D := CharacterWeightDecomposition.ofLinearization F.over.hom C.dual.obj L rfl
  obtain ⟨wd, hSEd⟩ := shortExact_dual_of_locallySplit α β w hSE hsplit
  have hBcoh : SheafOfModules.IsCoherent C₁.dual.obj :=
    dualFiniteLocallyFreeSheaf_isCoherent C₁
  let Pb := FiniteLocallyFreeSheaf.pullback q
  let eC : (Scheme.Modules.pullback q).obj C.obj ≅ (Scheme.Modules.pullback q).obj C.obj :=
    equivariantConormalPullbackIso (G := (T).X) i'
  let u (E : FiniteLocallyFreeSheaf F.scheme) :
      (Pb.obj E).obj ≅ (Scheme.Modules.pullback q).obj E.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E)
  let d (E : FiniteLocallyFreeSheaf F.scheme) :
      (Pb.obj E.dual).obj ≅ (Pb.obj E).dual.obj :=
    (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso q E)
  let eFLF : Pb.obj C ≅ Pb.obj C :=
    ObjectProperty.isoMk _ (u C ≪≫ eC ≪≫ (u C).symm)
  have hL_eq : L.pullbackIso.hom =
      (u C.dual).inv ≫ (d C).hom ≫
        (pre eFLF.inv.hom).app (𝟙_ _) ≫ (d C).inv ≫ (u C.dual).hom := by
    rw [equivariantNormalLinearization_pullbackIso, equivariantNormalPullbackIso_eq]
    rfl
  have hnat_dual (E₁ E₂ : FiniteLocallyFreeSheaf F.scheme) (f : E₁ ⟶ E₂) :
      (Scheme.Modules.pullback q).map ((pre f.hom).app (𝟙_ _)) ≫ (u E₁.dual).inv ≫ (d E₁).hom =
      (u E₂.dual).inv ≫ (d E₂).hom ≫ (pre ((Pb.map f).hom)).app (𝟙_ _) := by
    have hn := congrArg (fun φ => φ.hom)
      (FiniteLocallyFreeSheaf.pullbackDualIso_naturality (f := q) (E := E₁) (F := E₂) f)
    change (Pb.map (ObjectProperty.homMk ((pre f.hom).app (𝟙_ _)) : E₂.dual ⟶ E₁.dual)).hom ≫
        (d E₁).hom =
      (d E₂).hom ≫ (pre (Pb.map f).hom).app (𝟙_ _) at hn
    have h1 : (Pb.map (ObjectProperty.homMk ((pre f.hom).app (𝟙_ _)) : E₂.dual ⟶ E₁.dual)).hom =
        (u E₂.dual).hom ≫ (Scheme.Modules.pullback q).map ((pre f.hom).app (𝟙_ _)) ≫
          (u E₁.dual).inv := by
      simp [Pb, u, FiniteLocallyFreeSheaf.pullback_map_hom]
    rw [h1] at hn
    have h2 := congrArg (fun φ => (u E₂.dual).inv ≫ φ) hn
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h2
  have heqToHom_appTop : ∀ {Y₁ Y₂ : Scheme.{0}} (h : Y₁ = Y₂) (x : Γ(Y₂, ⊤)),
      (eqToHom h).appTop.hom x = (h.symm ▸ x : Γ(Y₁, ⊤)) := by
    rintro Y₁ _ rfl x
    simp
  have hcharEq (b : ℤ) :
      (fst (T).X (Over.mk F.over.hom)).left.appTop χℂ[b] =
      (fst (T).X (Over.mk F.over.hom)).left.appTop
        ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
          (Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
            (MonoidAlgebra.single (χ b) (1 : ℂ))) := by
    exact congrArg ((fst (T).X (Over.mk F.over.hom)).left.appTop)
      (heqToHom_appTop (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1))) _)
  have hβ_flf : eFLF.inv.hom ≫ (Pb.map βf).hom =
      (Pb.map βf).hom ≫
        globalSectionsSmul (Pb.obj C₂).obj s_pos := by
    have hpb : (Pb.map βf).hom =
        (u C).hom ≫ (Scheme.Modules.pullback q).map β ≫ (u C₂).inv :=
      FiniteLocallyFreeSheaf.pullback_map_hom q βf
    change (u C).hom ≫ eC.inv ≫ (u C).inv ≫ (Pb.map βf).hom = _
    rw [hpb]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hβ, globalSectionsSmul_naturality]
  have hα_flf : (Pb.map αf).hom ≫ eFLF.inv.hom =
      globalSectionsSmul (Pb.obj C₁).obj s_neg ≫
        (Pb.map αf).hom := by
    have hpb : (Pb.map αf).hom =
        (u C₁).hom ≫ (Scheme.Modules.pullback q).map α ≫ (u C).inv :=
      FiniteLocallyFreeSheaf.pullback_map_hom q αf
    change (Pb.map αf).hom ≫ (u C).hom ≫ eC.inv ≫ (u C).inv = _
    rw [hpb]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hα, ← globalSectionsSmul_naturality_assoc]
  have hιd : (Scheme.Modules.pullback q).map βd ≫ L.pullbackIso.hom =
      globalSectionsSmul ((Scheme.Modules.pullback q).obj C₂.dual.obj) s_pos ≫
        (Scheme.Modules.pullback q).map βd := by
    rw [hL_eq]
    have hn : (Scheme.Modules.pullback q).map βd ≫ (u C.dual).inv ≫ (d C).hom =
        (u C₂.dual).inv ≫ (d C₂).hom ≫ (pre (Pb.map βf).hom).app (𝟙_ _) :=
      hnat_dual C C₂ βf
    rw [reassoc_of% hn]
    have hpre : (pre (Pb.map βf).hom).app (𝟙_ _) ≫
        (pre eFLF.inv.hom).app (𝟙_ _) =
        globalSectionsSmul (Pb.obj C₂).dual.obj s_pos ≫
          (pre (Pb.map βf).hom).app (𝟙_ _) := by
      calc (pre (Pb.map βf).hom).app (𝟙_ _) ≫
              (pre eFLF.inv.hom).app (𝟙_ _)
          = (pre (eFLF.inv.hom ≫ (Pb.map βf).hom)).app (𝟙_ _) := by
              rw [MonoidalClosed.pre_map]; rfl
        _ = (pre ((Pb.map βf).hom ≫
              globalSectionsSmul (Pb.obj C₂).obj s_pos)).app (𝟙_ _) := by
              rw [hβ_flf]
        _ = (pre (globalSectionsSmul (Pb.obj C₂).obj s_pos)).app (𝟙_ _) ≫
              (pre (Pb.map βf).hom).app (𝟙_ _) := by
              rw [MonoidalClosed.pre_map]; rfl
        _ = globalSectionsSmul (Pb.obj C₂).dual.obj s_pos ≫
              (pre (Pb.map βf).hom).app (𝟙_ _) := by
              rw [pre_globalSectionsSmul, ihom_map_globalSectionsSmul]
    rw [reassoc_of% hpre, ← globalSectionsSmul_naturality_assoc,
      ← globalSectionsSmul_naturality_assoc]
    have hnat' : (u C₂.dual).inv ≫ (d C₂).hom ≫
        (pre (Pb.map βf).hom).app (𝟙_ _) ≫
        (d C).inv ≫ (u C.dual).hom =
        (Scheme.Modules.pullback q).map βd := by
      have h1 := congrArg (fun f => f ≫ (d C).inv ≫ (u C.dual).hom) hn
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h1.symm
    rw [hnat']
  have hπd : L.pullbackIso.hom ≫ (Scheme.Modules.pullback q).map αd =
      (Scheme.Modules.pullback q).map αd ≫
        globalSectionsSmul ((Scheme.Modules.pullback q).obj C₁.dual.obj) s_neg := by
    rw [hL_eq]
    have hn : (Scheme.Modules.pullback q).map αd ≫ (u C₁.dual).inv ≫ (d C₁).hom =
        (u C.dual).inv ≫ (d C).hom ≫ (pre (Pb.map αf).hom).app (𝟙_ _) :=
      hnat_dual C₁ C αf
    have hn' : (u C.dual).hom ≫ (Scheme.Modules.pullback q).map αd =
        (d C).hom ≫ (pre (Pb.map αf).hom).app (𝟙_ _) ≫
          (d C₁).inv ≫ (u C₁.dual).hom := by
      have h1 := congrArg (fun f => (u C.dual).hom ≫ f ≫ (d C₁).inv ≫ (u C₁.dual).hom) hn
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h1
      exact h1
    simp only [Category.assoc]
    rw [hn']
    simp only [Iso.inv_hom_id_assoc]
    have hpre : (pre eFLF.inv.hom).app (𝟙_ _) ≫
        (pre (Pb.map αf).hom).app (𝟙_ _) =
        (pre (Pb.map αf).hom).app (𝟙_ _) ≫
          globalSectionsSmul (Pb.obj C₁).dual.obj s_neg := by
      calc (pre eFLF.inv.hom).app (𝟙_ _) ≫
              (pre (Pb.map αf).hom).app (𝟙_ _)
          = (pre ((Pb.map αf).hom ≫ eFLF.inv.hom)).app (𝟙_ _) := by
              rw [MonoidalClosed.pre_map]; rfl
        _ = (pre (globalSectionsSmul (Pb.obj C₁).obj s_neg ≫
              (Pb.map αf).hom)).app (𝟙_ _) := by
              rw [hα_flf]
        _ = (pre (Pb.map αf).hom).app (𝟙_ _) ≫
              (pre (globalSectionsSmul (Pb.obj C₁).obj s_neg)).app (𝟙_ _) := by
              rw [MonoidalClosed.pre_map]; rfl
        _ = (pre (Pb.map αf).hom).app (𝟙_ _) ≫
              globalSectionsSmul (Pb.obj C₁).dual.obj s_neg := by
              rw [pre_globalSectionsSmul, ihom_map_globalSectionsSmul]
    rw [reassoc_of% hpre, globalSectionsSmul_naturality]
    have hnat' : (u C.dual).inv ≫ (d C).hom ≫
        (pre (Pb.map αf).hom).app (𝟙_ _) ≫
        (d C₁).inv ≫ (u C₁.dual).hom =
        (Scheme.Modules.pullback q).map αd := by
      rw [← hn', Iso.inv_hom_id_assoc]
    simp only [← Category.assoc] at hnat' ⊢
    rw [hnat']
  have hιd' : (Scheme.Modules.pullback q).map βd ≫ L.pullbackIso.hom =
      globalSectionsSmul ((Scheme.Modules.pullback q).obj C₂.dual.obj)
        ((fst (T).X (Over.mk F.over.hom)).left.appTop
          ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
            (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
              (MonoidAlgebra.single (χ 1) (1 : ℂ)))) ≫
        (Scheme.Modules.pullback q).map βd := by
    rw [← hcharEq 1]; exact hιd
  have hπd' : L.pullbackIso.hom ≫ (Scheme.Modules.pullback q).map αd =
      (Scheme.Modules.pullback q).map αd ≫
        globalSectionsSmul ((Scheme.Modules.pullback q).obj C₁.dual.obj)
          ((fst (T).X (Over.mk F.over.hom)).left.appTop
            ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
              (Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
                (MonoidAlgebra.single (χ (-1)) (1 : ℂ)))) := by
    rw [← hcharEq (-1)]; exact hπd
  obtain ⟨hz, hpos, hneg⟩ := characterWeightSummand_of_shortExact F.over.hom
    βd αd wd hSEd hBcoh 1 (-1) (by decide) L D hιd' hπd'
  refine ⟨?_, ?_⟩
  · intro b hb
    refine hz (-b) ?_
    intro hmem
    apply hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    omega
  · rintro ⟨a, ha⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hpos
    · exact hneg

end HodgeAtoms
