module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_normal_cone_degree_one_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_geometric_chain_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.chart_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.linear_form

/-!
# Compatibility of degree-one evaluations on chart pieces

This is the general version of `eval_compat_of_chart` without the étale and smoothness
hypotheses, stated with the chart formula in the form used by `torsorEvalCompatPieceAux`.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

variable {U U' P P' : Scheme.{u}}
  {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
  [IsClosedImmersion i] [IsClosedImmersion i']

/-- **Degree-one compatibility.** The comparison map determined on affine charts by the graded
maps intertwines the two degree-one embeddings through the conormal square map. -/
theorem eval_compat_of_chart_general (eq : i' ≫ q = h ≫ i)
    (α : (Over.mk i'.normalConeToBase) ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase))
    (hα : ∀ (O : P.affineOpens) (O' : P'.affineOpens) (le : O'.1 ≤ q ⁻¹ᵁ O.1),
      let φ := (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom
      ∃ hφ : i.ker.ideal O ≤ (i'.ker.ideal O').comap φ,
        ∀ (T : Scheme.{u}) (c : T ⟶ (Over.mk i'.normalConeToBase).left)
          (χ : T ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)),
          c ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O' →
          c ≫ α.left ≫ pullback.fst (Over.mk i.normalConeToBase).hom h ≫
            (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
            pullback.fst (GradedChart i).toBase i =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i).cover.f O)
    {j : yoneda.obj (Over.mk i.normalConeToBase) ⟶ LinearForms i.conormal.obj (UnitModule U)}
    {j' : yoneda.obj (Over.mk i'.normalConeToBase) ⟶ LinearForms i'.conormal.obj (UnitModule U')}
    (_hj : IsNormalConeDegreeOneEmbedding i
      (HodgeAtoms.normalConeAmbientGluingIso i) j)
    (_hj' : IsNormalConeDegreeOneEmbedding i'
      (HodgeAtoms.normalConeAmbientGluingIso i') j') :
    let pointD := fun (T : Over U') => ((Over.mapPullbackAdj h).homEquiv T _).symm
    let transport := fun (T : Over U') (M : U.Modules)
        (x : (PB ((Over.map h).obj T)).obj M ⟶
          (PB ((Over.map h).obj T)).obj (UnitModule U)) =>
      (Scheme.Modules.pullbackComp T.hom h).hom.app M ≫ x ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
          (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom
    let eval := fun (T : Over U') (b : T ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase)) =>
      transport T i.conormal.obj (j.app (op ((Over.map h).obj T)) (pointD T b))
    let eval' := fun (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase) =>
      show (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') from j'.app (op T) c
    ∀ (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase),
      eval T (c ≫ α) = (PB T).map (conormalSquareMap eq) ≫ eval' T c := by
  intro pointD transport eval eval' T c
  let b : (Over.map h).obj T ⟶ Over.mk i.normalConeToBase := pointD T (c ≫ α)
  have hbl : b.left = c.left ≫ α.left ≫ pullback.fst (Over.mk i.normalConeToBase).hom h :=
    Category.assoc _ _ _
  let m : (Scheme.Modules.pullback (T.hom ≫ h)).obj i.conormal.obj ⟶
      (Scheme.Modules.pullback (T.hom ≫ h)).obj (UnitModule U) :=
    j.app (op ((Over.map h).obj T)) b
  let m' : (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') := j'.app (op T) c
  change (Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj ≫ m ≫
      (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom =
    (PB T).map (conormalSquareMap eq) ≫ m'
  rw [← cancel_mono (Scheme.Modules.pullbackObjUnitIso T.hom).hom]
  let ℓ : (Scheme.Modules.pullback (T.hom ≫ h)).obj i.conormal.obj ⟶ 𝟙_ T.left.Modules :=
    m ≫ (Scheme.Modules.pullbackObjUnitIso (T.hom ≫ h)).hom
  let ℓ' : (PB T).obj i'.conormal.obj ⟶ 𝟙_ T.left.Modules :=
    m' ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom
  have lhs : ((Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj ≫ m ≫
      (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).hom =
      (Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj ≫ ℓ := by
    simp only [Category.assoc]
    exact congrArg (fun z => (Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj ≫ m ≫ z)
      (Scheme.Modules.pullbackObjUnitIso_comp T.hom h)
  have rhs : ((PB T).map (conormalSquareMap eq) ≫ m') ≫
      (Scheme.Modules.pullbackObjUnitIso T.hom).hom = (PB T).map (conormalSquareMap eq) ≫ ℓ' :=
    Category.assoc _ _ _
  rw [lhs, rhs]
  apply pullback_conormal_hom_ext_pullbackSections (g := T.hom) (hh := h) (ii := i)
  intro V φ O hO
  set σ : Γ(i.conormal.obj, i ⁻¹ᵁ V) :=
    Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
      (i.pullbackSections i.ker.sheaf V φ) with hσ
  have hO₁ : O ≤ T.hom ⁻¹ᵁ (h ⁻¹ᵁ (i ⁻¹ᵁ V)) := hO
  set τ := Scheme.Modules.Hom.app (conormalSquareMap eq) (h ⁻¹ᵁ (i ⁻¹ᵁ V))
    (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl σ) with hτ
  have e1 : ((Scheme.Modules.pullbackComp T.hom h).hom.app i.conormal.obj ≫ ℓ).app O
      (T.hom.pullbackSectionsLE ((Scheme.Modules.pullback h).obj i.conormal.obj)
        (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O hO₁
        (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl σ)) =
      ℓ.app O ((T.hom ≫ h).pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) O hO σ) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact congrArg (ℓ.app O) (Scheme.Hom.pullbackSectionsLE_comp_hom h i.conormal.obj
      (i ⁻¹ᵁ V) T.hom (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl hO₁ σ)
  have e2 : ((PB T).map (conormalSquareMap eq) ≫ ℓ').app O
      (T.hom.pullbackSectionsLE ((Scheme.Modules.pullback h).obj i.conormal.obj)
        (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O hO₁
        (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl σ)) =
      ℓ'.app O (T.hom.pullbackSectionsLE i'.conormal.obj (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O hO₁ τ) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact congrArg (ℓ'.app O) (Scheme.Hom.pullbackSectionsLE_naturality T.hom
      ((Scheme.Modules.pullback h).obj i.conormal.obj) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O hO₁
      (conormalSquareMap eq) _)
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine TopCat.Presheaf.IsSheaf.section_ext (𝟙_ T.left.Modules : T.left.Modules).isSheaf
    (fun y hy => ?_)
  -- Choose affine charts around the image of `y`.
  have hVy : i (h (T.hom y)) ∈ V := hO hy
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWV⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open hVy V.2
  have hpt : ∀ z : U', q (i' z) = i (h z) := fun z => congrArg (fun f : U' ⟶ P => f z) eq
  have hq : q (i' (T.hom y)) = i (h (T.hom y)) := hpt _
  have hyq : i' (T.hom y) ∈ q ⁻¹ᵁ W := by
    show q (i' (T.hom y)) ∈ W
    rw [hq]
    exact hyW
  obtain ⟨_, ⟨W', hW', rfl⟩, hyW', hW'W⟩ :=
    P'.isBasis_affineOpens.exists_subset_of_mem_open hyq (q ⁻¹ᵁ W).2
  change W ≤ V at hWV
  change W' ≤ q ⁻¹ᵁ W at hW'W
  set R : T.left.Opens := O ⊓ T.hom ⁻¹ᵁ (i' ⁻¹ᵁ W') with hRdef
  refine ⟨R, inf_le_left, ⟨hy, hyW'⟩, ?_⟩
  have n1 : ∀ t, (𝟙_ T.left.Modules : T.left.Modules).presheaf.map
        (homOfLE (inf_le_left : R ≤ O)).op (ℓ.app O t) =
      ℓ.app R (((Scheme.Modules.pullback (T.hom ≫ h)).obj i.conormal.obj).presheaf.map
        (homOfLE (inf_le_left : R ≤ O)).op t) := fun t =>
    (PresheafOfModules.naturality_apply ℓ.val (homOfLE (inf_le_left : R ≤ O)).op t).symm
  have n2 : ∀ t, (𝟙_ T.left.Modules : T.left.Modules).presheaf.map
        (homOfLE (inf_le_left : R ≤ O)).op (ℓ'.app O t) =
      ℓ'.app R (((PB T).obj i'.conormal.obj).presheaf.map
        (homOfLE (inf_le_left : R ≤ O)).op t) := fun t =>
    (PresheafOfModules.naturality_apply ℓ'.val (homOfLE (inf_le_left : R ≤ O)).op t).symm
  refine (n1 _).trans (Eq.trans ?_ (n2 _).symm)
  refine (congrArg (ℓ.app R) (Scheme.Hom.presheaf_map_pullbackSectionsLE (T.hom ≫ h)
    i.conormal.obj (i ⁻¹ᵁ V) O hO (homOfLE (inf_le_left : R ≤ O)) σ)).trans (Eq.trans ?_
      (congrArg (ℓ'.app R) (Scheme.Hom.presheaf_map_pullbackSectionsLE T.hom
        i'.conormal.obj (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O hO₁ (homOfLE (inf_le_left : R ≤ O)) τ)).symm)
  -- The sections of the ideals on the two charts.
  set φW : Γ(i.ker.sheaf, W) := i.ker.sheaf.presheaf.map (homOfLE hWV).op φ with hφW
  set x₀ : Γ(P, W) := Scheme.Modules.Hom.app i.ker.sheafι W φW with hx₀def
  have hx₀ : x₀ ∈ i.ker.sections W := i.ker.sheafι_app_mem W φW
  have hsm : i.ker.sectionMk x₀ hx₀ = φW := i.ker.sectionMk_sheafι_app φW
  have hx₀I : x₀ ∈ i.ker.ideal ⟨W, hW⟩ := by
    rw [← Scheme.IdealSheafData.sections_eq_ideal]
    exact hx₀
  have hx₁ : x₀ ∈ i.ker.ideal ⟨W, hW⟩ ^ 1 := by rwa [pow_one]
  obtain ⟨hφ, hα'⟩ := hα ⟨W, hW⟩ ⟨W', hW'⟩ hW'W
  set φq := (q.app W ≫ P'.presheaf.map (homOfLE hW'W).op).hom with hφq
  set x' : Γ(P', W') := φq x₀ with hx'def
  have hx'I : x' ∈ i'.ker.ideal ⟨W', hW'⟩ := hφ hx₀I
  have hx'₁ : x' ∈ i'.ker.ideal ⟨W', hW'⟩ ^ 1 := by rwa [pow_one]
  have hx' : x' ∈ i'.ker.sections W' := by
    have := hx'I
    rw [← Scheme.IdealSheafData.sections_eq_ideal] at this
    exact this
  set σW := Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W)
    (i.pullbackSections i.ker.sheaf W (i.ker.sectionMk x₀ hx₀)) with hσW
  set σ' := Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv (i' ⁻¹ᵁ W')
    (i'.pullbackSections i'.ker.sheaf W' (i'.ker.sectionMk x' hx')) with hσ'
  have hres : (Scheme.Modules.presheaf (X := U) i.conormal.obj).map (homOfLE (i.preimage_mono hWV)).op σ = σW := by
    rw [hσW, hsm, hφW]
    refine (PresheafOfModules.naturality_apply i.conormalObjIsoPullbackKer.inv.val
      (homOfLE (i.preimage_mono hWV)).op _).symm.trans ?_
    exact congrArg (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W))
      (Scheme.Hom.pullbackSections_restrict i i.ker.sheaf V (homOfLE hWV) φ)
  have hle : i' ⁻¹ᵁ W' ≤ h ⁻¹ᵁ (i ⁻¹ᵁ V) := by
    intro z hz
    have hz' : q (i' z) ∈ W := hW'W hz
    rw [hpt z] at hz'
    exact hWV hz'
  have hle' : i' ⁻¹ᵁ W' ≤ h ⁻¹ᵁ (i ⁻¹ᵁ W) := by
    intro z hz
    have hz' : q (i' z) ∈ W := hW'W hz
    rw [hpt z] at hz'
    exact hz'
  have hτ' : (Scheme.Modules.presheaf (X := U') i'.conormal.obj).map (homOfLE hle).op τ = σ' := by
    have h1 : (Scheme.Modules.presheaf (X := U') i'.conormal.obj).map (homOfLE hle).op τ =
        Scheme.Modules.Hom.app (conormalSquareMap eq) (i' ⁻¹ᵁ W')
          (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) (i' ⁻¹ᵁ W') hle σ) := by
      refine (PresheafOfModules.naturality_apply (conormalSquareMap eq).val
        (homOfLE hle).op _).symm.trans ?_
      exact congrArg (Scheme.Modules.Hom.app (conormalSquareMap eq) (i' ⁻¹ᵁ W'))
        (Scheme.Hom.presheaf_map_pullbackSectionsLE h i.conormal.obj (i ⁻¹ᵁ V)
          (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl (homOfLE hle) σ)
    have h2 : h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) (i' ⁻¹ᵁ W') hle σ =
        h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ W) (i' ⁻¹ᵁ W') hle' σW := by
      rw [← hres]
      exact (Scheme.Hom.pullbackSectionsLE_map h i.conormal.obj (i ⁻¹ᵁ V) (i' ⁻¹ᵁ W') hle
        (homOfLE (i.preimage_mono hWV)) hle' σ).symm
    have h3 := HodgeAtoms.conormalSquareMap_app_pullbackSectionsLE eq W W' hW'W
      (i.ker.sectionMk x₀ hx₀) (i'.ker.sectionMk x' hx')
      ((i'.ker.sheafι_app_sectionMk _ hx').trans
        (congrArg (q.appLE W W' hW'W) (i.ker.sheafι_app_sectionMk _ hx₀).symm))
      (i' ⁻¹ᵁ W') hle' le_rfl
    rw [h1, h2]
    refine h3.trans ?_
    exact congrArg (Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv (i' ⁻¹ᵁ W'))
      (Scheme.Hom.pullbackSectionsLE_self i' i'.ker.sheaf W' _)
  have hRW : R ≤ (T.hom ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ W) := fun z hz => hle' hz.2
  have hRW' : R ≤ T.hom ⁻¹ᵁ (i' ⁻¹ᵁ W') := inf_le_right
  have s1 : (T.hom ≫ h).pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) R
        ((inf_le_left : R ≤ O).trans hO) σ =
      (T.hom ≫ h).pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ W) R hRW σW := by
    rw [← hres]
    exact (Scheme.Hom.pullbackSectionsLE_map (T.hom ≫ h) i.conormal.obj (i ⁻¹ᵁ V) R _
      (homOfLE (i.preimage_mono hWV)) hRW σ).symm
  have s2 : T.hom.pullbackSectionsLE i'.conormal.obj (h ⁻¹ᵁ (i ⁻¹ᵁ V)) R
        ((inf_le_left : R ≤ O).trans hO₁) τ =
      T.hom.pullbackSectionsLE i'.conormal.obj (i' ⁻¹ᵁ W') R hRW' σ' := by
    rw [← hτ']
    exact (Scheme.Hom.pullbackSectionsLE_map T.hom i'.conormal.obj (h ⁻¹ᵁ (i ⁻¹ᵁ V)) R _
      (homOfLE hle) hRW' τ).symm
  refine (congrArg (ℓ.app R) s1).trans (Eq.trans ?_ (congrArg (ℓ'.app R) s2).symm)
  -- Compare on the open subscheme `R`.
  have hRR : (⊤ : R.toScheme.Opens) ≤ R.ι ⁻¹ᵁ R := R.ι_preimage_self.ge
  have hinj : Function.Injective (R.ι.appLE R ⊤ hRR) := by
    have e : ∀ g : R.ι ''ᵁ ⊤ ⟶ R, Function.Injective (T.left.presheaf.map g.op) := fun g => by
      rw [Subsingleton.elim g (eqToHom R.ι_image_top)]
      exact (ConcreteCategory.bijective_of_isIso _).injective
    rw [Scheme.Opens.ι_appLE]
    exact e _
  apply hinj
  have hSW : (⊤ : R.toScheme.Opens) ≤ (R.ι ≫ T.hom ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ W) := fun z _ => hRW z.2
  have hSW' : (⊤ : R.toScheme.Opens) ≤ (R.ι ≫ T.hom) ⁻¹ᵁ (i' ⁻¹ᵁ W') := fun z _ => hRW' z.2
  have L := linearForm_restrict j ((Over.map h).obj T) b R (i ⁻¹ᵁ W) hRW hRR hSW σW
  have L' := linearForm_restrict j' T c R (i' ⁻¹ᵁ W') hRW' hRR hSW' σ'
  -- The point of the chart over `W'` defined by `c` on `R`.
  have hsq := Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover
    (gradedStructureMap_coequifibered i'.ker)
    ((⟨W', hW'⟩ : P'.affineOpens) : P'.AffineZariskiSite)
  set cR : R.toScheme ⟶ (GradedChart i').glued :=
    R.ι ≫ c.left ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
      pullback.fst (GradedChart i').toBase i' with hcR
  have hcw : cR ≫ (GradedChart i').toBase = (R.ι ≫ T.hom) ≫ i' := by
    have we : (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
        pullback.snd (GradedChart i').toBase i' = i'.normalConeToBase :=
      Over.w (HodgeAtoms.normalConeAmbientGluingIso i').hom
    have wc : c.left ≫ i'.normalConeToBase = T.hom := Over.w c
    calc cR ≫ (GradedChart i').toBase
        = R.ι ≫ c.left ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.fst (GradedChart i').toBase i' ≫ (GradedChart i').toBase := by
          simp only [hcR, Category.assoc]
      _ = R.ι ≫ c.left ≫ ((HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.snd (GradedChart i').toBase i') ≫ i' := by
          rw [pullback.condition, Category.assoc]
      _ = R.ι ≫ (c.left ≫ i'.normalConeToBase) ≫ i' := by rw [we, Category.assoc]
      _ = (R.ι ≫ T.hom) ≫ i' := by rw [wc, Category.assoc]
  have hrange : Set.range ((R.ι ≫ T.hom) ≫ i') ⊆ Set.range (Scheme.Opens.ι (X := P') W') := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hRW' z.2
  set t : R.toScheme ⟶ Scheme.Opens.toScheme (X := P') W' :=
    IsOpenImmersion.lift (Scheme.Opens.ι (X := P') W') ((R.ι ≫ T.hom) ≫ i') hrange
    with ht
  have htw : t ≫ Scheme.Opens.ι (X := P') W' = cR ≫ (GradedChart i').toBase :=
    (IsOpenImmersion.lift_fac _ _ _).trans hcw.symm
  set χ' : R.toScheme ⟶ Spec (CommRingCat.of (i'.ker.ideal ⟨W', hW'⟩).AssociatedGraded) :=
    hsq.lift t cR htw with hχ'def
  have hχ' : cR = χ' ≫ (GradedChart i').cover.f ⟨W', hW'⟩ := (hsq.lift_snd _ _ _).symm
  have h1 : (R.ι ≫ c.left) ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
      pullback.fst (GradedChart i').toBase i' = χ' ≫ (GradedChart i').cover.f ⟨W', hW'⟩ :=
    (Category.assoc _ _ _).trans hχ'
  have h2 := hα' R.toScheme (R.ι ≫ c.left) χ' h1
  set gm := Ideal.AssociatedGraded.map φq hφ with hgm
  set χL := χ' ≫ Spec.map (CommRingCat.ofHom (R := (i.ker.ideal ⟨W, hW⟩).AssociatedGraded)
    (S := (i'.ker.ideal ⟨W', hW'⟩).AssociatedGraded) gm) with hχL
  have h3 : ((Over.homMk R.ι rfl : Over.mk (R.ι ≫ T.hom ≫ h) ⟶ (Over.map h).obj T) ≫ b).left ≫
      (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
        pullback.fst (GradedChart i).toBase i = χL ≫ (GradedChart i).cover.f ⟨W, hW⟩ := by
    have h4 : (R.ι ≫ b.left) ≫ (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
        pullback.fst (GradedChart i).toBase i = R.ι ≫ c.left ≫ α.left ≫
          pullback.fst (Over.mk i.normalConeToBase).hom h ≫
            (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
              pullback.fst (GradedChart i).toBase i := by
      rw [hbl]
      simp only [Category.assoc]
    exact h4.trans (h2.trans (Category.assoc _ _ _).symm)
  have A := degreeOne_embedding_class i _hj (Over.mk (R.ι ≫ T.hom ≫ h))
    ((Over.homMk R.ι rfl : Over.mk (R.ι ≫ T.hom ≫ h) ⟶ (Over.map h).obj T) ≫ b)
    ⟨W, hW⟩ χL h3 hSW ⟨x₀, hx₁⟩ hx₀
  have A' := degreeOne_embedding_class i' _hj' (Over.mk (R.ι ≫ T.hom))
    (Over.homMk R.ι rfl ≫ c) ⟨W', hW'⟩ χ' h1 hSW' ⟨x', hx'₁⟩ hx'
  refine L.symm.trans (A.trans (Eq.trans ?_ (A'.symm.trans L')))
  have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (R := (i.ker.ideal ⟨W, hW⟩).AssociatedGraded)
    (S := (i'.ker.ideal ⟨W', hW'⟩).AssociatedGraded) gm)
  have hn' := congrArg (fun f => f.hom (Ideal.AssociatedGraded.mk _ 1 ⟨x₀, hx₁⟩)) hn
  have hm : gm (Ideal.AssociatedGraded.mk _ 1 ⟨x₀, hx₁⟩) =
      Ideal.AssociatedGraded.mk _ 1 ⟨x', hx'₁⟩ :=
    Ideal.AssociatedGraded.map_mk φq hφ ⟨x₀, hx₁⟩
  rw [hχL, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  refine congrArg (χ'.appTop) (hn'.symm.trans ?_)
  exact congrArg (ConcreteCategory.hom (Scheme.ΓSpecIso _).inv) hm

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
