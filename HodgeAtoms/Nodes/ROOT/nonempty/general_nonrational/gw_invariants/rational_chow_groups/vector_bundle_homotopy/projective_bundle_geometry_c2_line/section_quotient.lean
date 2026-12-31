module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.quotient_along
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1.pullback_comparisons
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Identity
import TauCeti.AlgebraicGeometry.LineBundle.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The quotient `q : π^* A ⟶ O` pulled back along a section `s` of `π`, as a map
`A ⟶ s^* O`. -/
noncomputable def quotientAtSection {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules}
    {O : P.Modules} (q : (Scheme.Modules.pullback π).obj A ⟶ O) (s : T ⟶ P)
    (hs : s ≫ π = 𝟙 T) : A ⟶ (Scheme.Modules.pullback s).obj O :=
  (Scheme.Modules.pullbackId T).inv.app A ≫ quotientAlong q s (𝟙 T) hs

/-- `quotientAtSection` is `A ≅ s^* π^* A` followed by `s^* q`. -/
theorem quotientAtSection_def {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules}
    {O : P.Modules} (q : (Scheme.Modules.pullback π).obj A ⟶ O) (s : T ⟶ P)
    (hs : s ≫ π = 𝟙 T) :
    quotientAtSection q s hs = (Scheme.Modules.pullbackCompIsoId hs).inv.app A ≫
      (Scheme.Modules.pullback s).map q := by
  unfold quotientAtSection
  rw [quotientAlong_def, Scheme.Modules.pullbackCompIsoId_inv_app]
  simp only [Category.assoc]
  rfl

/-- Replacing the section by an equal one. -/
theorem quotientAtSection_congr {T P : Scheme.{u}} {π : P ⟶ T} {A : T.Modules}
    {O : P.Modules} (q : (Scheme.Modules.pullback π).obj A ⟶ O) {s s' : T ⟶ P} (h : s = s')
    (hs : s ≫ π = 𝟙 T) (hs' : s' ≫ π = 𝟙 T) :
    ∃ γ : (Scheme.Modules.pullback s).obj O ≅ (Scheme.Modules.pullback s').obj O,
      quotientAtSection q s hs ≫ γ.hom = quotientAtSection q s' hs' := by
  subst h
  exact ⟨Iso.refl _, Category.comp_id _⟩

/-- `quotientAtSection` along `r ≫ e`, computed on the source of `e`. -/
theorem quotientAtSection_comp {T P P' : Scheme.{u}} {π : P ⟶ T} {π' : P' ⟶ T} {A : T.Modules}
    {O : P.Modules} (q : (Scheme.Modules.pullback π).obj A ⟶ O) (e : P' ⟶ P)
    (hπ : e ≫ π = π') (r : T ⟶ P') (hr : r ≫ π' = 𝟙 T) (hre : (r ≫ e) ≫ π = 𝟙 T) :
    quotientAtSection q (r ≫ e) hre ≫ (Scheme.Modules.pullbackComp r e).inv.app O =
      (Scheme.Modules.pullbackCompIsoId hr).inv.app A ≫
        (Scheme.Modules.pullback r).map (quotientAlong q e π' hπ) := by
  have h1 := quotientAlong_pullback q r e π' hπ
  rw [quotientAlong_base q (r ≫ e) hr] at h1
  have h2 : (Scheme.Modules.pullback r).map (quotientAlong q e π' hπ) =
      (Scheme.Modules.pullbackComp r π').hom.app A ≫
        (Scheme.Modules.pullbackCongr hr).hom.app A ≫ quotientAlong q (r ≫ e) (𝟙 T) hre ≫
          (Scheme.Modules.pullbackComp r e).inv.app O := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp r e).app O).hom).mp
    refine h1.trans ?_
    simp only [Category.assoc, Iso.app_hom, Iso.inv_hom_id_app]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  rw [h2, Scheme.Modules.pullbackCompIsoId_inv_app, quotientAtSection]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  exact ((congrArg (_ ≫ ·) (Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackComp r π') A _)).trans
    (Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackCongr hr) A _)).symm

/-- A base change identity over the identity of `T` gives one along every section. -/
theorem quotientAtSection_baseChange {T P P' : Scheme.{u}} {π : P ⟶ T} {π' : P' ⟶ T}
    {A A' : T.Modules} {O : P.Modules} {O' : P'.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O) (q' : (Scheme.Modules.pullback π').obj A' ⟶ O')
    (τ : A ⟶ A') (e : P' ⟶ P) (hπ : e ≫ π = π') (ψ : (Scheme.Modules.pullback e).obj O ≅ O')
    (hψ : quotientAlong q e π' hπ ≫ ψ.hom = (Scheme.Modules.pullback π').map τ ≫ q')
    (r : T ⟶ P') (hr : r ≫ π' = 𝟙 T) (hre : (r ≫ e) ≫ π = 𝟙 T) :
    ∃ β : (Scheme.Modules.pullback (r ≫ e)).obj O ≅ (Scheme.Modules.pullback r).obj O',
      quotientAtSection q (r ≫ e) hre ≫ β.hom = τ ≫ quotientAtSection q' r hr := by
  refine ⟨((Scheme.Modules.pullbackComp r e).app O).symm ≪≫
    (Scheme.Modules.pullback r).mapIso ψ, ?_⟩
  have h1 := quotientAtSection_comp q e hπ r hr hre
  have h2 := (Scheme.Modules.pullbackCompIsoId hr).inv.naturality τ
  dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_map, Functor.comp_obj] at h2
  rw [quotientAtSection_def q' r hr, ← Category.assoc τ, h2, Category.assoc,
    ← Functor.map_comp, ← hψ, Functor.map_comp, ← Category.assoc, ← h1, Category.assoc]
  rfl

/-- Pullback along the identity is compatible with the tensor comparison. -/
theorem pullbackId_hom_app_δ {T : Scheme.{u}} (A M : T.Modules) :
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (𝟙 T)) A M ≫
        ((Scheme.Modules.pullbackId T).hom.app A ⊗ₘ (Scheme.Modules.pullbackId T).hom.app M) =
      (Scheme.Modules.pullbackId T).hom.app (A ⊗ M) :=
  TauCeti.SheafOfModules.pullback_id_δ T.sheaf A M

/-- The identification `r^* π^* ≅ 𝟭` of a section is compatible with the tensor comparisons. -/
theorem pullbackCompIsoId_inv_app_δ {T P : Scheme.{u}} {π : P ⟶ T} {r : T ⟶ P}
    (hr : r ≫ π = 𝟙 T) (A M : T.Modules) :
    (Scheme.Modules.pullbackCompIsoId hr).inv.app (A ⊗ M) ≫
        (Scheme.Modules.pullback r).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π) A M) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r) _ _ =
      (Scheme.Modules.pullbackCompIsoId hr).inv.app A ⊗ₘ
        (Scheme.Modules.pullbackCompIsoId hr).inv.app M := by
  have h1 := pullbackComp_hom_app_comp_δ r π A M
  have h2 := pullbackCongr_hom_app_comp_δ hr A M
  have h3 := pullbackId_hom_app_δ A M
  have h4 : (Scheme.Modules.pullback r).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π) A M) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r) _ _ ≫
        ((Scheme.Modules.pullbackCompIsoId hr).hom.app A ⊗ₘ
          (Scheme.Modules.pullbackCompIsoId hr).hom.app M) =
      (Scheme.Modules.pullbackCompIsoId hr).hom.app (A ⊗ M) := by
    simp only [Scheme.Modules.pullbackCompIsoId_hom_app]
    rw [← h3, reassoc_of% h2, reassoc_of% h1]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom]
  have h5 : ((Scheme.Modules.pullbackCompIsoId hr).hom.app A ⊗ₘ
        (Scheme.Modules.pullbackCompIsoId hr).hom.app M) ≫
      ((Scheme.Modules.pullbackCompIsoId hr).inv.app A ⊗ₘ
        (Scheme.Modules.pullbackCompIsoId hr).inv.app M) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    exact MonoidalCategory.id_tensorHom_id _ _
  have h6 := congrArg (fun k => (Scheme.Modules.pullbackCompIsoId hr).inv.app (A ⊗ M) ≫ k ≫
    ((Scheme.Modules.pullbackCompIsoId hr).inv.app A ⊗ₘ
        (Scheme.Modules.pullbackCompIsoId hr).inv.app M)) h4
  simp only [Category.assoc, h5] at h6
  rw [Iso.inv_hom_id_app_assoc] at h6
  refine Eq.trans ?_ h6
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- If a quotient `q'` of `π'^*(A ⊗ M)` is, up to an isomorphism, the quotient `q` of `π^* A` twisted
by `M`, then the same holds along every section. -/
theorem quotientAtSection_twist {T P P' : Scheme.{u}} {π : P ⟶ T} {π' : P' ⟶ T}
    {A M : T.Modules} {O : P.Modules} {O' : P'.Modules}
    (q : (Scheme.Modules.pullback π).obj A ⟶ O)
    (q' : (Scheme.Modules.pullback π').obj (A ⊗ M) ⟶ O') (e : P' ⟶ P) (hπ : e ≫ π = π')
    (ψ : O' ≅ (Scheme.Modules.pullback e).obj O ⊗ (Scheme.Modules.pullback π').obj M)
    (hψ : q' ≫ ψ.hom = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π') A M ≫
      (quotientAlong q e π' hπ ⊗ₘ 𝟙 ((Scheme.Modules.pullback π').obj M)))
    (r : T ⟶ P') (hr : r ≫ π' = 𝟙 T) (hre : (r ≫ e) ≫ π = 𝟙 T)
    [IsIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r)
      ((Scheme.Modules.pullback e).obj O) ((Scheme.Modules.pullback π').obj M))] :
    ∃ Φ : (Scheme.Modules.pullback r).obj O' ≅ (Scheme.Modules.pullback (r ≫ e)).obj O ⊗ M,
      quotientAtSection q' r hr ≫ Φ.hom = quotientAtSection q (r ≫ e) hre ⊗ₘ 𝟙 M := by
  refine ⟨(Scheme.Modules.pullback r).mapIso ψ ≪≫
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r)
      ((Scheme.Modules.pullback e).obj O) ((Scheme.Modules.pullback π').obj M)) ≪≫
    MonoidalCategory.tensorIso ((Scheme.Modules.pullbackComp r e).app O)
      ((Scheme.Modules.pullbackCompIsoId hr).app M), ?_⟩
  have h1 := quotientAtSection_comp q e hπ r hr hre
  have h2 := pullbackCompIsoId_inv_app_δ hr A M
  have h3 : (Scheme.Modules.pullback r).map q' ≫ (Scheme.Modules.pullback r).map ψ.hom =
      (Scheme.Modules.pullback r).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π') A M) ≫
        (Scheme.Modules.pullback r).map
          (quotientAlong q e π' hπ ⊗ₘ 𝟙 ((Scheme.Modules.pullback π').obj M)) := by
    rw [← Functor.map_comp, hψ, Functor.map_comp]
  have h4 := Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback r)
    (quotientAlong q e π' hπ) (𝟙 ((Scheme.Modules.pullback π').obj M))
  have h5 : (Scheme.Modules.pullbackCompIsoId hr).inv.app A ≫
        (Scheme.Modules.pullback r).map (quotientAlong q e π' hπ) ≫
          (Scheme.Modules.pullbackComp r e).hom.app O = quotientAtSection q (r ≫ e) hre := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have h6 : (Scheme.Modules.pullbackCompIsoId hr).inv.app M ≫
      (Scheme.Modules.pullback r).map (𝟙 ((Scheme.Modules.pullback π').obj M)) ≫
        (Scheme.Modules.pullbackCompIsoId hr).hom.app M = 𝟙 M := by
    rw [CategoryTheory.Functor.map_id]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id_app _ _)
  rw [quotientAtSection_def q' r hr]
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, MonoidalCategory.tensorIso_hom,
    Iso.app_hom, Category.assoc]
  rw [reassoc_of% h3, ← reassoc_of% h4, reassoc_of% h2]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom]
  exact congrArg₂ (· ⊗ₘ ·) h5 h6

end HodgeAtoms.Stack
