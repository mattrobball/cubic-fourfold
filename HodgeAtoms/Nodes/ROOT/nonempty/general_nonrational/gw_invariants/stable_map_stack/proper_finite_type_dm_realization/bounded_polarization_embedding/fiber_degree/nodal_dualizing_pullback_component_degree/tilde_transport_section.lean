module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct ChangeOfRings

namespace HodgeAtoms

universe u

/-- Let `a` identify the pullback of a sheaf `L` to `Spec A` with the sheaf of a module `M`. The
induced identification of the pullback of `L` to `Spec B` with the sheaf of a module `N`, given by
an isomorphism `B ⊗ M ≅ N`, sends the pullback of the section of an element `y` of `M` to the
section of the image of `1 ⊗ y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.tilde_transport_section"]
theorem tilde_transport_section {W : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (f : Spec (CommRingCat.of A) ⟶ W) (g : Spec (CommRingCat.of B) ⟶ W)
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f = g) (L : W.Modules)
    (M : ModuleCat.{u} A) (N : ModuleCat.{u} B)
    (a : (Scheme.Modules.pullback f).obj L ≅ (tilde.functor (CommRingCat.of A)).obj M)
    (E : ModuleCat.of B (B ⊗[A] M) ≅ N)
    (b : (Scheme.Modules.pullback g).obj L ≅ (tilde.functor (CommRingCat.of B)).obj N)
    (hb : b = ((Scheme.Modules.pullbackCongr h).app L).symm ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).app
        L).symm ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso a ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := B) M ≪≫ E))
    (m : Γ((Scheme.Modules.pullback f).obj L, ⊤)) (y : M)
    (hm : a.hom.app ⊤ m = tilde.toOpen (R := CommRingCat.of A) M ⊤ y) :
    b.hom.app ⊤ (((Scheme.Modules.pullbackCongr h).hom.app L).app ⊤
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).hom.app
        L).app ⊤ ((Spec.map (CommRingCat.ofHom (algebraMap A B))).pullbackSectionsLE _ ⊤ ⊤
          le_top m))) =
      tilde.toOpen (R := CommRingCat.of B) N ⊤ (E.hom ((1 : B) ⊗ₜ[A] y)) := by
  subst h hb
  let r := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let F := tilde.functor (CommRingCat.of B)
  let c := (Scheme.Modules.pullbackComp r f).app L
  let k := (Scheme.Modules.pullbackCongr (rfl : r ≫ f = r ≫ f)).app L
  let t := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app M
  let q := ModuleCat.extendScalarsAlgebraMapIso (S := B) M ≪≫ E
  let s := r.pullbackSectionsLE ((Scheme.Modules.pullback f).obj L) ⊤ ⊤ le_top m
  have hcancel : c.hom ≫ k.hom ≫ (k.symm ≪≫ c.symm ≪≫ (Scheme.Modules.pullback r).mapIso a ≪≫
      t ≪≫ F.mapIso q).hom = (Scheme.Modules.pullback r).map a.hom ≫ t.hom ≫ F.map q.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Functor.mapIso_hom]
  have h₁ := congrArg (fun z => z.app ⊤ s) hcancel
  have h₂ : ((Scheme.Modules.pullback r).map a.hom).app ⊤ s =
      r.pullbackSections ((tilde.functor (CommRingCat.of A)).obj M) ⊤
        (tilde.toOpen (R := CommRingCat.of A) M ⊤ y) := by
    have h := r.pullbackSectionsLE_naturality ((Scheme.Modules.pullback f).obj L) ⊤ ⊤ le_top
      a.hom m
    rw [hm] at h
    exact h.trans (Scheme.Hom.pullbackSectionsLE_top r _ _)
  have h₃ : t.hom.app ⊤ (r.pullbackSections ((tilde.functor (CommRingCat.of A)).obj M) ⊤
        (tilde.toOpen (R := CommRingCat.of A) M ⊤ y)) =
      tilde.toOpen (R := CommRingCat.of B)
        ((ModuleCat.extendScalars (algebraMap A B)).obj M) ⊤ ((1 : B) ⊗ₜ[A, algebraMap A B] y) := by
    refine (congrArg (fun z => t.hom.app ⊤ z)
      (Scheme.Hom.pullbackSections_apply r _ ⊤ _)).trans ?_
    exact TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen
      (CommRingCat.ofHom (algebraMap A B)) M y
  have h₄ : (F.map q.hom).app ⊤ (tilde.toOpen (R := CommRingCat.of B)
        ((ModuleCat.extendScalars (algebraMap A B)).obj M) ⊤
          ((1 : B) ⊗ₜ[A, algebraMap A B] y)) =
      tilde.toOpen (R := CommRingCat.of B) N ⊤ (q.hom ((1 : B) ⊗ₜ[A, algebraMap A B] y)) :=
    TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen (R := CommRingCat.of B) q.hom ⊤ _
  have h₅ : q.hom ((1 : B) ⊗ₜ[A, algebraMap A B] y) = E.hom ((1 : B) ⊗ₜ[A] y) :=
    congrArg E.hom (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul M (1 : B) y)
  calc _ = (F.map q.hom).app ⊤ (t.hom.app ⊤
        (((Scheme.Modules.pullback r).map a.hom).app ⊤ s)) := h₁
    _ = _ := by rw [h₂, h₃, h₄, h₅]

end HodgeAtoms
