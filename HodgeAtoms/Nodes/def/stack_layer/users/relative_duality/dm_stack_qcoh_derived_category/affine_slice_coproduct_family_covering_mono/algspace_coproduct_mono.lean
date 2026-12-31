module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.algspace_coproduct_mono_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.algspace_sheaf_coproduct_algebraic
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductDecomposition
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The inclusions of a finite coproduct in the category of algebraic spaces are
monomorphisms. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_mono.algspace_coproduct_mono"]
theorem affineSlice_algSpaceCoproduct_mono {n : ℕ} (F : Fin n → AlgSpace.{u})
    (S : AlgSpace.{u}) (inj : ∀ k, F k ⟶ S)
    (hcol : IsColimit (Cofan.mk S inj)) :
    ∀ k, Mono (inj k) := by
  obtain ⟨P, leg, ⟨hP⟩, hPalg⟩ := affineSlice_sheafCoproduct_isAlgebraicSpace F
  let S0 : AlgSpace.{u} := ⟨P.obj, hPalg⟩
  let ι0 : ∀ k, F k ⟶ S0 := fun k => ObjectProperty.homMk (leg k).hom
  let Φ : AlgSpace.{u} ⥤ Sheaf Scheme.fppfTopology.{u} (Type u) :=
    { obj := fun X => ⟨X.obj, X.property.isSheaf⟩
      map := fun f => ObjectProperty.homMk f.hom
      map_id := fun X => by
        apply ObjectProperty.hom_ext
        simp
      map_comp := fun f g => by
        apply ObjectProperty.hom_ext
        simp }
  have hΦι : ∀ k, Φ.map (ι0 k) = leg k :=
    fun k => ObjectProperty.homMk_eta (leg k)
  have hΦhom : ∀ {X Y : AlgSpace.{u}} (f : X ⟶ Y), (Φ.map f).hom = f.hom :=
    fun f => rfl
  have hmono0 : ∀ k, Mono (ι0 k) := by
    intro k
    have hsh : Mono (leg k) := affineSlice_sheafCoproduct_mono leg hP k
    haveI : Mono (leg k) := hsh
    have hpres : Mono (leg k).hom := by
      rw [NatTrans.mono_iff_mono_app]
      intro T
      rw [mono_iff_injective]
      exact Stacks.CategoryTheory.Sheaf.injective_app_of_mono (leg k) T.unop
    haveI := hpres
    exact ObjectProperty.mono_homMk _
  have h0 : IsColimit (Cofan.mk S0 ι0) := by
    refine Cofan.IsColimit.mk (Cofan.mk S0 ι0)
      (fun s => ObjectProperty.homMk
        (hP.desc (Cofan.mk _ (fun j => Φ.map (s.inj j)))).hom) ?_ ?_
    · intro s j
      have hfac : leg j ≫ hP.desc (Cofan.mk _ (fun i => Φ.map (s.inj i))) =
          Φ.map (s.inj j) := by
        have h := hP.fac (Cofan.mk _ (fun i => Φ.map (s.inj i))) (Discrete.mk j)
        simpa using h
      have hhom : (leg j).hom ≫
          (hP.desc (Cofan.mk _ (fun i => Φ.map (s.inj i)))).hom =
          (s.inj j).hom := by
        have h := congrArg (fun f : Φ.obj (F j) ⟶ Φ.obj s.pt => f.hom) hfac
        simpa [hΦhom] using h
      apply ObjectProperty.hom_ext
      show (leg j).hom ≫
          (hP.desc (Cofan.mk _ (fun i => Φ.map (s.inj i)))).hom = (s.inj j).hom
      exact hhom
    · intro s m hm
      have hm' : ∀ j, leg j ≫ Φ.map m = Φ.map (s.inj j) := by
        intro j
        have h := congrArg Φ.map (hm j)
        rw [Functor.map_comp] at h
        simpa [hΦι] using h
      have huniq := hP.uniq (Cofan.mk _ (fun j => Φ.map (s.inj j))) (Φ.map m)
        (fun ⟨j⟩ => by simpa using hm' j)
      apply ObjectProperty.hom_ext
      have h := congrArg (fun f : Φ.obj S0 ⟶ Φ.obj s.pt => f.hom) huniq
      simpa [hΦhom] using h
  let e1 : S ⟶ S0 := hcol.desc (Cofan.mk S0 ι0)
  have he1 : ∀ k, inj k ≫ e1 = ι0 k := fun k => by
    have h := hcol.fac (Cofan.mk S0 ι0) (Discrete.mk k)
    simpa using h
  let e2 : S0 ⟶ S := h0.desc (Cofan.mk S inj)
  have he2 : ∀ k, ι0 k ≫ e2 = inj k := fun k => by
    have h := h0.fac (Cofan.mk S inj) (Discrete.mk k)
    simpa using h
  have h12 : e1 ≫ e2 = 𝟙 S := by
    have h := hcol.uniq (Cofan.mk S inj) (e1 ≫ e2) (fun ⟨j⟩ => by
      show inj j ≫ (e1 ≫ e2) = inj j
      rw [← Category.assoc, he1 j, he2 j])
    rwa [IsColimit.desc_self] at h
  have h21 : e2 ≫ e1 = 𝟙 S0 := by
    have h := h0.uniq (Cofan.mk S0 ι0) (e2 ≫ e1) (fun ⟨j⟩ => by
      show ι0 j ≫ (e2 ≫ e1) = ι0 j
      rw [← Category.assoc, he2 j, he1 j])
    rwa [IsColimit.desc_self] at h
  intro k
  haveI : Mono (ι0 k) := hmono0 k
  haveI : IsIso e2 := ⟨⟨e1, h21, h12⟩⟩
  rw [← he2 k]
  infer_instance

end HodgeAtoms.Stack
