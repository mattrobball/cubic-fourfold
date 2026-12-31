module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_cart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- Cancel a Cartesian chart square on discrete fibres, retaining the prescribed
maps to the two schemes. -/
theorem bigJFixed_test_pullback {B C : StackInGroupoids.{0}} {Z D U X : Scheme.{0}}
    {p : St[B] ⟶ St[C]} {v : St[schemeStack D] ⟶ St[B]} {l : St[schemeStack X] ⟶ St[C]}
    {a : St[schemeStack Z] ⟶ St[B]} {k : Z ⟶ D} {r : Z ⟶ U} {s : D ⟶ X} {f : U ⟶ X}
    {c : v ≫ p ≅ sm(s;D,X) ≫ l} {d : a ≫ p ≅ sm(r;Z,U) ≫ (sm(f;U,X) ≫ l)}
    (h : IsTwoCartesianWithCell p l v sm(s;D,X) c)
    (h' : IsTwoCartesianWithCell p (sm(f;U,X) ≫ l) a sm(r;Z,U) d)
    (α : sm(k;Z,D) ≫ v ≅ a) (ρ : sm(k;Z,D) ≫ sm(s;D,X) ≅ sm(r;Z,U) ≫ sm(f;U,X))
    (comm : ∀ V x, (p.app V).toFunctor.map (cellAt α.hom V x) ≫ cellAt d.hom V x =
      cellAt c.hom V (((schemeStackMap k).app V).toFunctor.obj x) ≫
        (l.app V).toFunctor.map (cellAt ρ.hom V x)) :
    IsPullback k r s f := by
  obtain ⟨_,full,_⟩ := isTwoCartesianWithCell_iff_points.mp h
  obtain ⟨_,full',surj⟩ := isTwoCartesianWithCell_iff_points.mp h'
  have w : k ≫ s = r ≫ f := by
    have e := cellAt ρ.hom ⟨op Z⟩ (ULift.up (Discrete.mk (𝟙 Z)))
    rw [schemeStackMap_def, schemeStackMap_def, schemeStackMap_def, schemeStackMap_def] at e
    have e' : (𝟙 Z ≫ k) ≫ s = (𝟙 Z ≫ r) ≫ f := Discrete.eq_of_hom e
    simpa using e'
  refine IsPullback.mk' w ?_ ?_
  · intro W x y hk hr
    let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op W⟩
    let i : St[schemeStack Z].obj V := ⟨⟨x⟩⟩
    let j : St[schemeStack Z].obj V := ⟨⟨y⟩⟩
    have ik : ((schemeStackMap k).app V).toFunctor.obj i =
        ((schemeStackMap k).app V).toFunctor.obj j := by
      rw [schemeStackMap_def]
      exact congrArg (fun t => ULift.up (Discrete.mk t)) hk
    have ir : ((schemeStackMap r).app V).toFunctor.obj i =
        ((schemeStackMap r).app V).toFunctor.obj j := by
      rw [schemeStackMap_def]
      exact congrArg (fun t => ULift.up (Discrete.mk t)) hr
    let g := cellAt α.inv V i ≫ (v.app V).toFunctor.map (eqToHom ik) ≫ cellAt α.hom V j
    suffices e : (p.app V).toFunctor.map g ≫ cellAt d.hom V j =
        cellAt d.hom V i ≫ ((sm(f;U,X) ≫ l).app V).toFunctor.map (eqToHom ir) by
      exact Discrete.eq_of_hom (full' V i j g (eqToHom ir) e).choose
    have hα : cellAt α.inv V i ≫ cellAt α.hom V i = 𝟙 _ :=
      congrArg (fun z => cellAt z V i) α.inv_hom_id
    have hi := comm V i
    have hj := comm V j
    have nat := (c.hom.as.app V).toNatTrans.naturality (eqToHom ik)
    change (p.app V).toFunctor.map ((v.app V).toFunctor.map (eqToHom ik)) ≫
        cellAt c.hom V (((schemeStackMap k).app V).toFunctor.obj j) =
        cellAt c.hom V (((schemeStackMap k).app V).toFunctor.obj i) ≫
        (l.app V).toFunctor.map (((schemeStackMap s).app V).toFunctor.map (eqToHom ik)) at nat
    have hb : ((schemeStackMap s).app V).toFunctor.map (eqToHom ik) ≫ cellAt ρ.hom V j =
        cellAt ρ.hom V i ≫ ((schemeStackMap f).app V).toFunctor.map (eqToHom ir) :=
      Discrete.hom_eq (X := _) (Y := _)
    dsimp only [g]
    erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hj,
      ← Category.assoc ((p.app V).toFunctor.map ((v.app V).toFunctor.map (eqToHom ik))), nat,
      Category.assoc (cellAt c.hom V _), ← Functor.map_comp, hb, Functor.map_comp,
      ← Category.assoc (cellAt c.hom V _), ← hi, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, hα, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  · intro W x y hxy
    let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op W⟩
    let i : St[schemeStack D].obj V := ⟨⟨x⟩⟩
    let j : St[schemeStack U].obj V := ⟨⟨y⟩⟩
    have ij : ((schemeStackMap s).app V).toFunctor.obj i =
        ((schemeStackMap f).app V).toFunctor.obj j := by
      rw [schemeStackMap_def, schemeStackMap_def]
      exact congrArg (fun t => ULift.up (Discrete.mk t)) hxy
    obtain ⟨z,b,e,he⟩ := surj V ((v.app V).toFunctor.obj i) j
      (cellAt c.hom V i ≫ (l.app V).toFunctor.map (eqToHom ij))
    let g := cellAt α.hom V z ≫ b
    let t := cellAt ρ.hom V z ≫ ((schemeStackMap f).app V).toFunctor.map e ≫ eqToHom ij.symm
    have ht : (p.app V).toFunctor.map g ≫ cellAt c.hom V i =
        cellAt c.hom V (((schemeStackMap k).app V).toFunctor.obj z) ≫ (l.app V).toFunctor.map t := by
      change (p.app V).toFunctor.map b ≫ cellAt c.hom V i ≫ (l.app V).toFunctor.map (eqToHom ij) =
        cellAt d.hom V z ≫ (l.app V).toFunctor.map (((schemeStackMap f).app V).toFunctor.map e) at he
      dsimp only [g,t]
      erw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc (cellAt c.hom V _),
        ← comm, Category.assoc _ (cellAt d.hom V z), ← Category.assoc (cellAt d.hom V z), ← he]
      simp only [Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
      erw [Functor.map_comp, Category.assoc, Category.comp_id]
    obtain ⟨m,_,_⟩ := full V _ i g t ht
    refine ⟨z.down.as, ?_, ?_⟩
    · rw [schemeStackMap_def] at m
      exact Discrete.eq_of_hom m
    · rw [schemeStackMap_def] at e
      exact Discrete.eq_of_hom e

end HodgeAtoms.Stack
