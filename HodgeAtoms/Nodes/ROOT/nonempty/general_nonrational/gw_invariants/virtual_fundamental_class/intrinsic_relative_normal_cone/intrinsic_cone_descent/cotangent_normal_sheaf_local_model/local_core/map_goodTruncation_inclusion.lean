module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_nat_iso_comp

public noncomputable section
open CategoryTheory Limits HomologicalComplex
namespace HodgeAtoms.Stack

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex A ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- The two normalized components of the inclusion of the good truncation
determine its transport by an exact functor. -/
theorem map_goodTruncation_inclusion
    (d : Arrow A) (e : d ≅ (goodTruncationArrow A).obj K)
    (i : (cochainDoubleFunctor A 0).obj d ⟶ K.truncGE 0) :
    let W := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let L : CochainComplex B ℤ := W.obj K
    let b := F.mapArrow.obj d
    let e' := F.mapArrow.mapIso e ≪≫ goodTruncationArrowMapIso F K
    let h : (ComplexShape.up ℤ).Rel 0 1 := rfl
    ∀ (j : (cochainDoubleFunctor B 0).obj b ⟶ L.truncGE 0)
      (u : L.truncGE 0 ≅ W.obj (K.truncGE 0)),
    L.πTruncGE 0 ≫ u.hom = W.map (K.πTruncGE 0) →
    cokernel.π (K.d (-1) 0) ≫ e.inv.left ≫ (doubleXIso₀ d.hom h).inv ≫ i.f 0 =
      (K.πTruncGE 0).f 0 →
    (doubleXIso₁ d.hom h (by decide)).inv ≫ i.f 1 =
      e.hom.right ≫ kernel.ι (K.d 1 2) ≫ (K.πTruncGE 0).f 1 →
    cokernel.π (L.d (-1) 0) ≫ e'.inv.left ≫ (doubleXIso₀ b.hom h).inv ≫ j.f 0 =
      (L.πTruncGE 0).f 0 →
    (doubleXIso₁ b.hom h (by decide)).inv ≫ j.f 1 =
      e'.hom.right ≫ kernel.ι (L.d 1 2) ≫ (L.πTruncGE 0).f 1 →
    j ≫ u.hom = (cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ W.map i := by
  intro W L b e' h j u hu h₀i h₁i h₀j h₁j
  have hWmap : ∀ {X Y : CochainComplex A ℤ} (φ : X ⟶ Y) (n : ℤ),
      (W.map φ).f n = F.map (φ.f n) :=
    fun φ n => Functor.mapHomologicalComplex_map_f F _ φ n
  obtain ⟨hspec0, hspec1⟩ := cochainDoubleFunctorMapComplexIso_spec F 0 d
  have hspec0' : ((cochainDoubleFunctorMapComplexIso F 0).hom.app d).f 0 =
      (doubleXIso₀ b.hom h).hom ≫ F.map (doubleXIso₀ d.hom h).inv := hspec0
  have hspec1' : ((cochainDoubleFunctorMapComplexIso F 0).hom.app d).f 1 =
      (doubleXIso₁ b.hom h (by decide)).hom ≫
        F.map (doubleXIso₁ d.hom h (by decide)).inv := hspec1
  have hπ0 : (L.πTruncGE 0).f 0 ≫ u.hom.f 0 = F.map ((K.πTruncGE 0).f 0) :=
    congrArg (fun φ : L ⟶ W.obj (K.truncGE 0) => φ.f 0) hu
  have hπ1 : (L.πTruncGE 0).f 1 ≫ u.hom.f 1 = F.map ((K.πTruncGE 0).f 1) :=
    congrArg (fun φ : L ⟶ W.obj (K.truncGE 0) => φ.f 1) hu
  have he'right : e'.hom.right =
      F.map e.hom.right ≫ (goodTruncationArrowMapIso F K).hom.right := rfl
  have he'invleft : e'.inv.left =
      (goodTruncationArrowMapIso F K).inv.left ≫ F.map e.inv.left := rfl
  have hgoodhom_inv_left : (goodTruncationArrowMapIso F K).hom.left ≫
      (goodTruncationArrowMapIso F K).inv.left =
      𝟙 (F.obj (cokernel (K.d (-1) 0))) :=
    congrArg (fun φ => φ.left) (Iso.hom_inv_id (goodTruncationArrowMapIso F K))
  have hπgood : F.map (cokernel.π (K.d (-1) 0)) ≫
      (goodTruncationArrowMapIso F K).hom.left = cokernel.π (L.d (-1) 0) :=
    PreservesCokernel.π_iso_hom F (K.d (-1) 0)
  have hmc : F.map (cokernel.π (K.d (-1) 0)) =
      cokernel.π (L.d (-1) 0) ≫ (goodTruncationArrowMapIso F K).inv.left := by
    calc F.map (cokernel.π (K.d (-1) 0))
        = F.map (cokernel.π (K.d (-1) 0)) ≫
            𝟙 (F.obj (cokernel (K.d (-1) 0))) := (Category.comp_id _).symm
      _ = F.map (cokernel.π (K.d (-1) 0)) ≫
            ((goodTruncationArrowMapIso F K).hom.left ≫
              (goodTruncationArrowMapIso F K).inv.left) :=
          congrArg _ hgoodhom_inv_left.symm
      _ = (F.map (cokernel.π (K.d (-1) 0)) ≫
            (goodTruncationArrowMapIso F K).hom.left) ≫
            (goodTruncationArrowMapIso F K).inv.left :=
          (Category.assoc _ _ _).symm
      _ = cokernel.π (L.d (-1) 0) ≫
            (goodTruncationArrowMapIso F K).inv.left :=
          congrArg (· ≫ (goodTruncationArrowMapIso F K).inv.left) hπgood
  have hpre : F.map (cokernel.π (K.d (-1) 0) ≫ e.inv.left) =
      cokernel.π (L.d (-1) 0) ≫ e'.inv.left := by
    calc F.map (cokernel.π (K.d (-1) 0) ≫ e.inv.left)
        = F.map (cokernel.π (K.d (-1) 0)) ≫ F.map e.inv.left := F.map_comp _ _
      _ = (cokernel.π (L.d (-1) 0) ≫
            (goodTruncationArrowMapIso F K).inv.left) ≫ F.map e.inv.left :=
          congrArg (· ≫ F.map e.inv.left) hmc
      _ = cokernel.π (L.d (-1) 0) ≫
            ((goodTruncationArrowMapIso F K).inv.left ≫ F.map e.inv.left) :=
          Category.assoc _ _ _
      _ = cokernel.π (L.d (-1) 0) ≫ e'.inv.left :=
          congrArg _ he'invleft.symm
  have hrightι' : (goodTruncationArrowMapIso F K).hom.right ≫
      kernel.ι (L.d 1 2) = F.map (kernel.ι (K.d 1 2)) :=
    goodTruncationArrowMapIso_right_ι F K
  haveI : IsIso e'.inv.left := Arrow.isIso_left e'.inv
  haveI : Epi (F.map (cokernel.π (K.d (-1) 0) ≫ e.inv.left)) := by
    rw [hpre]
    exact epi_comp _ _
  apply HomologicalComplex.from_double_hom_ext (i₀ := 0) (i₁ := 1)
  · apply (cancel_epi (F.map (cokernel.π (K.d (-1) 0) ≫ e.inv.left) ≫
      (doubleXIso₀ b.hom h).inv)).mp
    simp only [HomologicalComplex.comp_f, hWmap, hpre, hspec0']
    exact calc
      ((cokernel.π (L.d (-1) 0) ≫ e'.inv.left) ≫ (doubleXIso₀ b.hom h).inv) ≫
          j.f 0 ≫ u.hom.f 0
        = (cokernel.π (L.d (-1) 0) ≫ e'.inv.left ≫ (doubleXIso₀ b.hom h).inv ≫
            j.f 0) ≫ u.hom.f 0 := by
          simp only [Category.assoc]
      _ = (L.πTruncGE 0).f 0 ≫ u.hom.f 0 := by
          rw [h₀j]
      _ = F.map ((K.πTruncGE 0).f 0) := hπ0
      _ = F.map (cokernel.π (K.d (-1) 0) ≫ e.inv.left ≫
            (doubleXIso₀ d.hom h).inv ≫ i.f 0) := by
          rw [← h₀i]
      _ = F.map ((cokernel.π (K.d (-1) 0) ≫ e.inv.left) ≫
            ((doubleXIso₀ d.hom h).inv ≫ i.f 0)) := by
          rw [Category.assoc]
      _ = F.map (cokernel.π (K.d (-1) 0) ≫ e.inv.left) ≫
            F.map ((doubleXIso₀ d.hom h).inv ≫ i.f 0) := F.map_comp _ _
      _ = ((cokernel.π (L.d (-1) 0) ≫ e'.inv.left) ≫
            ((doubleXIso₀ b.hom h).inv ≫ (doubleXIso₀ b.hom h).hom)) ≫
            F.map ((doubleXIso₀ d.hom h).inv ≫ i.f 0) := by
          rw [hpre, Iso.inv_hom_id, Category.comp_id]
      _ = ((cokernel.π (L.d (-1) 0) ≫ e'.inv.left) ≫ (doubleXIso₀ b.hom h).inv ≫
            (doubleXIso₀ b.hom h).hom) ≫
            F.map ((doubleXIso₀ d.hom h).inv ≫ i.f 0) := by
          simp only [Category.assoc]
      _ = ((cokernel.π (L.d (-1) 0) ≫ e'.inv.left) ≫ (doubleXIso₀ b.hom h).inv) ≫
            ((doubleXIso₀ b.hom h).hom ≫ F.map (doubleXIso₀ d.hom h).inv) ≫
            F.map (i.f 0) := by
          simp only [Functor.map_comp, Category.assoc]
  · apply (cancel_epi (doubleXIso₁ b.hom h (by decide)).inv).mp
    simp only [HomologicalComplex.comp_f, hWmap]
    exact calc
      (doubleXIso₁ b.hom h (by decide)).inv ≫ j.f 1 ≫ u.hom.f 1
        = ((doubleXIso₁ b.hom h (by decide)).inv ≫ j.f 1) ≫ u.hom.f 1 := by
          simp only [Category.assoc]
      _ = (e'.hom.right ≫ kernel.ι (L.d 1 2) ≫ (L.πTruncGE 0).f 1) ≫
            u.hom.f 1 := by
          rw [h₁j]
      _ = e'.hom.right ≫ kernel.ι (L.d 1 2) ≫ ((L.πTruncGE 0).f 1 ≫
            u.hom.f 1) := by
          simp only [Category.assoc]
      _ = e'.hom.right ≫ kernel.ι (L.d 1 2) ≫
            F.map ((K.πTruncGE 0).f 1) := by
          rw [hπ1]
      _ = ((F.map e.hom.right ≫ (goodTruncationArrowMapIso F K).hom.right) ≫
            kernel.ι (L.d 1 2)) ≫ F.map ((K.πTruncGE 0).f 1) := by
          rw [he'right]
          simp only [Category.assoc]
      _ = (F.map e.hom.right ≫ ((goodTruncationArrowMapIso F K).hom.right ≫
            kernel.ι (L.d 1 2))) ≫ F.map ((K.πTruncGE 0).f 1) := by
          rw [Category.assoc (F.map e.hom.right)
            (goodTruncationArrowMapIso F K).hom.right (kernel.ι (L.d 1 2))]
      _ = (F.map e.hom.right ≫ F.map (kernel.ι (K.d 1 2))) ≫
            F.map ((K.πTruncGE 0).f 1) := by
          rw [hrightι']
      _ = F.map ((e.hom.right ≫ kernel.ι (K.d 1 2)) ≫
            (K.πTruncGE 0).f 1) := by
          rw [← F.map_comp, ← F.map_comp]
      _ = F.map (e.hom.right ≫ kernel.ι (K.d 1 2) ≫
            (K.πTruncGE 0).f 1) := by
          rw [Category.assoc]
      _ = F.map ((doubleXIso₁ d.hom h (by decide)).inv ≫ i.f 1) := by
          rw [← h₁i]
      _ = F.map (doubleXIso₁ d.hom h (by decide)).inv ≫ F.map (i.f 1) := by
          rw [F.map_comp]
      _ = (𝟙 b.right) ≫ F.map (doubleXIso₁ d.hom h (by decide)).inv ≫
            F.map (i.f 1) := by
          rw [Category.id_comp]
      _ = ((doubleXIso₁ b.hom h (by decide)).inv ≫
            (doubleXIso₁ b.hom h (by decide)).hom) ≫
            F.map (doubleXIso₁ d.hom h (by decide)).inv ≫ F.map (i.f 1) := by
          rw [Iso.inv_hom_id]
      _ = (doubleXIso₁ b.hom h (by decide)).inv ≫
            (doubleXIso₁ b.hom h (by decide)).hom ≫
            F.map (doubleXIso₁ d.hom h (by decide)).inv ≫ F.map (i.f 1) := by
          simp only [Category.assoc]
      _ = (doubleXIso₁ b.hom h (by decide)).inv ≫
            ((cochainDoubleFunctorMapComplexIso F 0).hom.app d).f 1 ≫
            F.map (i.f 1) := by
          rw [hspec1']
          simp only [Category.assoc]


end HodgeAtoms.Stack
