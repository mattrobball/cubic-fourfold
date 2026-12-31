module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionsBaseChange

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The comparison of the two ways to pull `E` back along a section, over free schemes. -/
theorem pullback_section_bridge {T S S' : Scheme.{u}} (M : T.Modules)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (s' : T ⟶ S') (hs : s' ≫ π' = 𝟙 T) (hs2 : (s' ≫ f) ≫ π = 𝟙 T) :
    (Scheme.Modules.pullbackComp s' f).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackComp (s' ≫ f) π).hom.app M ≫
        (Scheme.Modules.pullbackCongr hs2).hom.app M ≫
        (Scheme.Modules.pullbackId T).hom.app M =
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp f π).hom.app M ≫
          (Scheme.Modules.pullbackCongr hsq).hom.app M ≫
          (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app M ≫
          (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app M)) ≫
        (Scheme.Modules.pullbackComp s' π').hom.app M ≫
        (Scheme.Modules.pullbackCongr hs).hom.app M ≫
        (Scheme.Modules.pullbackId T).hom.app M := by
  have hassoc1 := Stacks.Modules.pullbackComp_congr_assoc s' f π (s' ≫ f) rfl
    (π' ≫ 𝟙 T) hsq (𝟙 T) hs2 M
  have hassoc2 := Stacks.Modules.pullbackComp_congr_assoc s' π' (𝟙 T) (𝟙 T)
    hs (π' ≫ 𝟙 T) rfl (𝟙 T) (Category.id_comp _) M
  let i : (Scheme.Modules.pullback (𝟙 T)).obj M ⟶ M := (Scheme.Modules.pullbackId T).hom.app M
  have n1 : (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback π').map i) ≫
        (Scheme.Modules.pullbackComp s' π').hom.app M =
      (Scheme.Modules.pullbackComp s' π').hom.app ((Scheme.Modules.pullback (𝟙 T)).obj M) ≫
        (Scheme.Modules.pullback (s' ≫ π')).map i :=
    (Scheme.Modules.pullbackComp s' π').hom.naturality i
  have n2 : (Scheme.Modules.pullback (s' ≫ π')).map i ≫
        (Scheme.Modules.pullbackCongr hs).hom.app M =
      (Scheme.Modules.pullbackCongr hs).hom.app ((Scheme.Modules.pullback (𝟙 T)).obj M) ≫
        (Scheme.Modules.pullback (𝟙 T)).map i :=
    (Scheme.Modules.pullbackCongr hs).hom.naturality i
  have n3 : (Scheme.Modules.pullbackComp (𝟙 T) (𝟙 T)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 T))).hom.app M ≫ i =
      (Scheme.Modules.pullback (𝟙 T)).map i ≫ i := by
    rw [← Category.assoc, Scheme.Modules.pullbackComp_id_hom]
  change (Scheme.Modules.pullbackComp s' f).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackComp (s' ≫ f) π).hom.app M ≫
        (Scheme.Modules.pullbackCongr hs2).hom.app M ≫ i =
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp f π).hom.app M ≫
          (Scheme.Modules.pullbackCongr hsq).hom.app M ≫
          (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app M ≫
          (Scheme.Modules.pullback π').map i) ≫
        (Scheme.Modules.pullbackComp s' π').hom.app M ≫
        (Scheme.Modules.pullbackCongr hs).hom.app M ≫ i
  clear_value i
  have hinv : (Scheme.Modules.pullback s').map
        ((Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app M) ≫
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp π' (𝟙 T)).hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact (Scheme.Modules.pullback s').map_id _
  have hr : ∀ {A B : Scheme.{u}} (g : A ⟶ B) (N : B.Modules),
      (Scheme.Modules.pullbackCongr (rfl : g = g)).hom.app N = 𝟙 _ := fun _ _ => rfl
  simp only [hr, Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id,
    Functor.map_comp, Category.assoc] at hassoc1 hassoc2 ⊢
  have hB : (Scheme.Modules.pullbackComp s' (π' ≫ 𝟙 T)).hom.app M ≫
        (Scheme.Modules.pullbackCongr
          (show s' ≫ (π' ≫ 𝟙 T) = 𝟙 T by rw [Category.comp_id, hs])).hom.app M ≫ i =
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app M) ≫
        (Scheme.Modules.pullback s').map ((Scheme.Modules.pullback π').map i) ≫
        (Scheme.Modules.pullbackComp s' π').hom.app M ≫
        (Scheme.Modules.pullbackCongr hs).hom.app M ≫ i := by
    rw [reassoc_of% n1, reassoc_of% n2, ← n3]
    have hC := congrArg (fun m => (Scheme.Modules.pullback s').map
      ((Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app M) ≫ m ≫ i) hassoc2
    simp only [Category.assoc, reassoc_of% hinv] at hC
    exact hC
  have hA := congrArg (· ≫ i) hassoc1
  simp only [Category.assoc] at hA
  exact hA.symm.trans (congrArg (fun m => (Scheme.Modules.pullback s').map
    ((Scheme.Modules.pullbackComp f π).hom.app M) ≫ (Scheme.Modules.pullback s').map
      ((Scheme.Modules.pullbackCongr hsq).hom.app M) ≫ m) hB)

/-- An inclusion square pulled back along a section `s'` of `π'`, over free schemes. -/
theorem isInclSquare_pullback_section {T S S' : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T)
    (θ : E' ⟶ E) (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (L : InvertibleSheaf S) (L' : InvertibleSheaf S')
    (eLine : (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj L')
    (t : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (t' : L'.obj ⟶ (Scheme.Modules.pullback π').obj E'.obj)
    (h : IsInclSquare E E' θ f π π' hsq L L' eLine t t')
    (s' : T ⟶ S') (hs : s' ≫ π' = 𝟙 T) (hs2 : (s' ≫ f) ≫ π = 𝟙 T) :
    (Scheme.Modules.pullback s').map (eLine.inv.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
          ((InvertibleSheaf.toFiniteLocallyFree _).obj L))) ≫
      (Scheme.Modules.pullbackComp s' f).hom.app L.obj ≫
      (Scheme.Modules.pullback (s' ≫ f)).map t ≫
      (Scheme.Modules.pullbackComp (s' ≫ f) π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hs2).hom.app E.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E.obj =
    (Scheme.Modules.pullback s').map t' ≫
      (Scheme.Modules.pullbackComp s' π').hom.app E'.obj ≫
      (Scheme.Modules.pullbackCongr hs).hom.app E'.obj ≫
      (Scheme.Modules.pullbackId T).hom.app E'.obj ≫ θ.hom := by
  have hb := pullback_section_bridge E.obj f π π' hsq s' hs hs2
  have h0 := congrArg (Scheme.Modules.pullback s').map
    ((isInclSquare_iff E E' θ f π π' hsq L L' eLine t t').1 h)
  have hn := (Scheme.Modules.pullbackComp s' f).hom.naturality t
  have hn1 := (Scheme.Modules.pullbackComp s' π').hom.naturality θ.hom
  have hn2 := (Scheme.Modules.pullbackCongr hs).hom.naturality θ.hom
  have hn3 : (Scheme.Modules.pullback (𝟙 T)).map θ.hom ≫ (Scheme.Modules.pullbackId T).hom.app E.obj =
      (Scheme.Modules.pullbackId T).hom.app E'.obj ≫ θ.hom :=
    (Scheme.Modules.pullbackId T).hom.naturality θ.hom
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn hn1 hn2
  simp only [Functor.map_comp, Category.assoc] at h0 hb ⊢
  rw [← reassoc_of% hn, hb, reassoc_of% h0, reassoc_of% hn1, reassoc_of% hn2, hn3]

end HodgeAtoms.Stack
