module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.conormal_comparison
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.split_correction_iso
import all HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.split_correction_iso
import StacksFrontier.CategoryTheory.Sites.Modules.ConormalIdealRestriction
import Mathlib.Algebra.TrivSqZeroExt.Basic

public section

open CategoryTheory Stacks.CategoryTheory.Sheaf Stacks.Sites.Conormal
open TauCeti.SheafOfModules (ringCatSheaf)
open PresheafOfModulesOfCommRing

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A derivation extending the conormal class on the kernel suffices for
surjectivity on degree minus one in the cotangent triangle. -/
theorem towerCotangentBaseChange_epi_of_derivation
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {Q R O : Sheaf J CommRingCat.{u}}
    [J.WEqualsLocallyBijective CommRingCat.{u}]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory (targetModules.{u,u,u} J O)]
    (g : Q ⟶ R) (h : R ⟶ O) [Presheaf.IsLocallySurjective J h.hom]
    (D : Derivation' ((PresheafOfModules.pushforward.{u} (F := 𝟭 C)
      (R := (ringCatSheaf O).obj)
      (Functor.whiskerRight h.hom (forget₂ CommRingCat RingCat.{u}))).obj
        (Stacks.Sites.Conormal.conormalSheaf.{u,u,u,u} J R O h).val) g.hom)
    (hd : ∀ (U : Cᵒᵖ) (x : kernelIdeal h.hom U),
      D.d x.val = conormalClass.{u,u,u,u} J R R O (𝟙 R) h U x) :
    Epi ((DerivedCategory.homologyFunctor _ (-1)).map
      (DerivedCategory.Q.map (towerCotangentBaseChange.{u,u,u} J g h))) := by
  let M : SheafOfModules.{u} (ringCatSheaf O) := Stacks.Sites.Conormal.conormalSheaf.{u,u,u,u} J R O h
  let P := trivSqZeroExtSheaf.{u} (K := J) O M
  let π := trivSqZeroExtSheaf_fst.{u} (K := J) O M
  let σ := trivSqZeroExtSheaf_inl.{u} (K := J) O M
  let t := derivationEquivTrivSqZeroExt.{u} (K := J) g h M D
  have hσ : σ ≫ π = 𝟙 O := by
    ext U x
    rfl
  have : Presheaf.IsLocallySurjective J π.hom :=
    Presheaf.isLocallySurjective_of_surjective J π.hom (fun U x => ⟨σ.hom.app U x, rfl⟩)
  let snd (U : Cᵒᵖ) (x : P.obj.obj U) : M.val.obj U :=
    (show TrivSqZeroExt (O.obj.obj U) (M.val.obj U) from x).snd
  let ρ : IdealRestriction.{u,u,u,u} π M :=
    { app := fun U => AddMonoidHom.mk' (fun x => snd U x.val) (fun _ _ => rfl)
      app_smul := by
        intro U r x
        let a : TrivSqZeroExt (O.obj.obj U) (M.val.obj U) := r
        let b : TrivSqZeroExt (O.obj.obj U) (M.val.obj U) := x.val
        have hb : b.fst = 0 := x.property
        have e := trivSqZeroExt_snd_mul_symm a b
        rw [hb, zero_smul, add_zero] at e
        exact e
      app_map := by
        intro U V f x
        let a : TrivSqZeroExt (O.obj.obj U) (M.val.obj U) := x.val
        exact trivSqZeroExt_snd_inl_add_inr ((O.obj.map f).hom a.fst)
          (id (α := M.val.obj V) (M.val.map f a.snd)) }
  refine towerCotangentBaseChange_epi_of_conormal g h t.val π σ t.property.1 hσ t.property.2
    (conormalDesc π M ρ) ?_
  intro U x hx
  exact (conormalDesc_conormalClass π M P (𝟙 P) ρ U ⟨_, hx⟩).trans
    ((trivSqZeroExt_snd_inl_add_inr ((h.hom.app U).hom x.val)
      (id (α := M.val.obj U) (D.d x.val))).trans (hd U x))

end HodgeAtoms.Stack
