module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.split_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.split_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.split_cocycle

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open scoped MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

/-- The split-sum isomorphism over plain schemes: given isomorphisms `φN` and
`φO` between the pullbacks of `θ^*N` and `θ^*O` along `a` and `q`, each
satisfying the unit and cocycle laws, and weights `w`, `w'` with `w' * w = 1`,
`u^*w = 1` and `m^*w = r^*w * b^*w`, the componentwise sum `Φ` (with `φO`
followed by scalar multiplication by `w` on the unit summand) is an
isomorphism intertwining `φN` and `φO ≫ w` along the inclusions, and satisfies
the unit and cocycle laws. -/
theorem splitVariableIso {P X V Z : Scheme} {a q : P ⟶ X} {u : X ⟶ P}
    {m b r : V ⟶ P}
    (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    {θ : X ⟶ Z} {N : Z.Modules}
    (φN : (pback a).obj ((pback θ).obj N) ≅ (pback q).obj ((pback θ).obj N))
    (φO : (pback a).obj ((pback θ).obj (𝟙_ Z.Modules)) ≅
      (pback q).obj ((pback θ).obj (𝟙_ Z.Modules)))
    (unitN : (pullbackId X).inv.app ((pback θ).obj N) ≫
      (pullbackCongr hua.symm).hom.app ((pback θ).obj N) ≫
      (pullbackComp u a).inv.app ((pback θ).obj N) ≫ (pback u).map φN.hom ≫
      (pullbackComp u q).hom.app ((pback θ).obj N) ≫
      (pullbackCongr huq).hom.app ((pback θ).obj N) ≫
      (pullbackId X).hom.app ((pback θ).obj N) = 𝟙 ((pback θ).obj N))
    (cocycleN : (pullbackComp m a).inv.app ((pback θ).obj N) ≫
        (pback m).map φN.hom ≫ (pullbackComp m q).hom.app ((pback θ).obj N) ≫
        (pullbackCongr hmq).hom.app ((pback θ).obj N) =
      (pullbackCongr hma).hom.app ((pback θ).obj N) ≫
        (pullbackComp b a).inv.app ((pback θ).obj N) ≫ (pback b).map φN.hom ≫
        (pullbackComp b q).hom.app ((pback θ).obj N) ≫
        (pullbackCongr hbq).hom.app ((pback θ).obj N) ≫
        (pullbackComp r a).inv.app ((pback θ).obj N) ≫ (pback r).map φN.hom ≫
        (pullbackComp r q).hom.app ((pback θ).obj N))
    (unitO : (pullbackId X).inv.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
      (pullbackCongr hua.symm).hom.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
      (pullbackComp u a).inv.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
      (pback u).map φO.hom ≫
      (pullbackComp u q).hom.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
      (pullbackCongr huq).hom.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
      (pullbackId X).hom.app ((pback θ).obj (𝟙_ Z.Modules)) =
        𝟙 ((pback θ).obj (𝟙_ Z.Modules)))
    (cocycleO : (pullbackComp m a).inv.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
        (pback m).map φO.hom ≫
        (pullbackComp m q).hom.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
        (pullbackCongr hmq).hom.app ((pback θ).obj (𝟙_ Z.Modules)) =
      (pullbackCongr hma).hom.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
        (pullbackComp b a).inv.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
        (pback b).map φO.hom ≫
        (pullbackComp b q).hom.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
        (pullbackCongr hbq).hom.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
        (pullbackComp r a).inv.app ((pback θ).obj (𝟙_ Z.Modules)) ≫
        (pback r).map φO.hom ≫
        (pullbackComp r q).hom.app ((pback θ).obj (𝟙_ Z.Modules)))
    (w w' : Γ(P, ⊤)) (hu_w : u.appTop w = 1)
    (hm_w : m.appTop w = r.appTop w * b.appTop w) (hw'w : w' * w = 1) :
    ∃ Φ : (pback a).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≅
        (pback q).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)),
      (pback a).map ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)) ≫ Φ.hom =
        φN.hom ≫ (pback q).map ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)) ∧
      (pback a).map ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)) ≫
          Φ.hom =
        φO.hom ≫ globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w ≫
          (pback q).map ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)) ∧
      ((pullbackId X).inv.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
        (pullbackCongr hua.symm).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
        (pullbackComp u a).inv.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
        (pback u).map Φ.hom ≫
        (pullbackComp u q).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
        (pullbackCongr huq).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
        (pullbackId X).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) =
          𝟙 ((pback θ).obj (N ⊞ 𝟙_ Z.Modules))) ∧
      ((pullbackComp m a).inv.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
          (pback m).map Φ.hom ≫
          (pullbackComp m q).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
          (pullbackCongr hmq).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) =
        (pullbackCongr hma).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
          (pullbackComp b a).inv.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
          (pback b).map Φ.hom ≫
          (pullbackComp b q).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
          (pullbackCongr hbq).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
          (pullbackComp r a).inv.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≫
          (pback r).map Φ.hom ≫
          (pullbackComp r q).hom.app ((pback θ).obj (N ⊞ 𝟙_ Z.Modules))) := by
  set pN : (pback θ).obj (N ⊞ 𝟙_ Z.Modules) ⟶ (pback θ).obj N :=
    (pback θ).map (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N) with hpNdef
  set jN : (pback θ).obj N ⟶ (pback θ).obj (N ⊞ 𝟙_ Z.Modules) :=
    (pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules) with hjNdef
  set pO : (pback θ).obj (N ⊞ 𝟙_ Z.Modules) ⟶ (pback θ).obj (𝟙_ Z.Modules) :=
    (pback θ).map (biprod.snd : N ⊞ 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules) with hpOdef
  set jO : (pback θ).obj (𝟙_ Z.Modules) ⟶ (pback θ).obj (N ⊞ 𝟙_ Z.Modules) :=
    (pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules) with hjOdef
  have h1 : jN ≫ pN = 𝟙 ((pback θ).obj N) := by
    rw [hjNdef, hpNdef, ← Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]
  have h2 : jN ≫ pO = 0 := by
    rw [hjNdef, hpOdef, ← Functor.map_comp, biprod.inl_snd]
    simp
  have h4 : jO ≫ pN = 0 := by
    rw [hjOdef, hpNdef, ← Functor.map_comp, biprod.inr_fst]
    simp
  have h3 : jO ≫ pO = 𝟙 ((pback θ).obj (𝟙_ Z.Modules)) := by
    rw [hjOdef, hpOdef, ← Functor.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id]
  have htot : pN ≫ jN + pO ≫ jO = 𝟙 ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) := by
    rw [hpNdef, hjNdef, hpOdef, hjOdef, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_add, biprod.total, CategoryTheory.Functor.map_id]
  have hsmulcomp : globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w ≫
        globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w' = 𝟙 _ := by
    rw [← globalSectionsSmul_mul, hw'w]
    exact globalSectionsSmul_one _
  have hsmulcomp' : globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w' ≫
        globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w = 𝟙 _ := by
    have hw'w2 : w * w' = 1 := by
      rw [mul_comm]
      exact hw'w
    rw [← globalSectionsSmul_mul, hw'w2]
    exact globalSectionsSmul_one _
  set Φhom : (pback a).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ⟶
      (pback q).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) :=
    (pback a).map pN ≫ φN.hom ≫ (pback q).map jN +
      (pback a).map pO ≫ (φO.hom ≫
        globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w) ≫
        (pback q).map jO with hΦdef
  set Φinv : (pback q).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ⟶
      (pback a).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) :=
    (pback q).map pN ≫ φN.inv ≫ (pback a).map jN +
      (pback q).map pO ≫ (globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w' ≫
        φO.inv) ≫ (pback a).map jO with hΨdef
  have hΦhomN : (pback a).map jN ≫ Φhom = φN.hom ≫ (pback q).map jN := by
    rw [hΦdef]
    exact map_inl_comp_split_sum (pback a) (pback q) h1 h2 φN.hom
      (φO.hom ≫ globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w)
  have hΦhomO : (pback a).map jO ≫ Φhom =
      (φO.hom ≫ globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w) ≫
        (pback q).map jO := by
    rw [hΦdef]
    exact map_inr_comp_split_sum (pback a) (pback q) h3 h4 φN.hom
      (φO.hom ≫ globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w)
  have hΦinvN : (pback q).map jN ≫ Φinv = φN.inv ≫ (pback a).map jN := by
    rw [hΨdef]
    exact map_inl_comp_split_sum (pback q) (pback a) h1 h2 φN.inv
      (globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w' ≫ φO.inv)
  have hΦinvO : (pback q).map jO ≫ Φinv =
      (globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w' ≫ φO.inv) ≫
        (pback a).map jO := by
    rw [hΨdef]
    exact map_inr_comp_split_sum (pback q) (pback a) h3 h4 φN.inv
      (globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w' ≫ φO.inv)
  have hΦΨ : Φhom ≫ Φinv = 𝟙 _ := by
    apply hom_ext_of_split (pback a) htot
    · rw [← Category.assoc, hΦhomN, Category.assoc, hΦinvN, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, hΦhomO, Category.assoc, hΦinvO]
      simp only [Category.assoc]
      rw [reassoc_of% hsmulcomp, reassoc_of% (Iso.hom_inv_id φO)]
      simp only [Category.comp_id]
  have hΨΦ : Φinv ≫ Φhom = 𝟙 _ := by
    apply hom_ext_of_split (pback q) htot
    · rw [← Category.assoc, hΦinvN, Category.assoc, hΦhomN, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, hΦinvO, Category.assoc, hΦhomO]
      simp only [Category.assoc]
      rw [reassoc_of% (Iso.inv_hom_id φO), reassoc_of% hsmulcomp']
      simp only [Category.comp_id]
  refine ⟨⟨Φhom, Φinv, hΦΨ, hΨΦ⟩, ?_, ?_, ?_, ?_⟩
  · exact hΦhomN
  · rw [← Category.assoc]
    exact hΦhomO
  · have hunithom := unit_law_of_split
      ((pullbackId X).inv ≫ (pullbackCongr hua.symm).hom ≫ (pullbackComp u a).inv)
      ((pullbackComp u q).hom ≫ (pullbackCongr huq).hom ≫ (pullbackId X).hom)
      htot hΦhomN hΦhomO
      (by simpa only [NatTrans.comp_app, Category.assoc, Functor.id_obj] using unitN)
      (by simpa only [NatTrans.comp_app, Category.assoc, Functor.id_obj] using
        splitWeightedUnit hua huq φO.hom unitO w hu_w)
    simpa only [NatTrans.comp_app, Category.assoc, Functor.id_obj] using hunithom
  · exact splitSumCocycle hma hbq hmq h1 h2 h3 h4 htot φN.hom
      (φO.hom ≫ globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w)
      cocycleN (splitWeightedCocycle hma hbq hmq φO.hom cocycleO w hm_w)

end HodgeAtoms
