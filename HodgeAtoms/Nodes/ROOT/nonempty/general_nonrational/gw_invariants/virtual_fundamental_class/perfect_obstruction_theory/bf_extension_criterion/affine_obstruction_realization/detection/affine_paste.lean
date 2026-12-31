module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.overlap_paste
import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_compatibility

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option quotPrecheck false in
local notation "R(" U ")" => StackInGroupoids.toSchPseudofunctor U

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent map for a glued extension restricts to the cotangent map for
the original extension after the comparison on the closed objects. -/
theorem affineObstruction_paste
    {U T V W S : StackInGroupoids.{u}}
    (hU : IsDeligneMumford U) (hT : IsDeligneMumford T)
    (hV : IsAlgebraicStack V) (hW : IsAlgebraicStack W) (hS : IsAlgebraicStack S)
    {f : R(T) ⟶ R(U)} {i : R(T) ⟶ R(W)} {j : R(U) ⟶ R(V)} {b : R(W) ⟶ R(V)}
    (w : f ≫ j = i ≫ b) {q : R(U) ⟶ R(S)} {v : R(V) ⟶ R(S)} {t : R(W) ⟶ R(S)}
    (e : j ≫ v ≅ q) (d : b ≫ v ≅ t) (γ : f ≫ q ≅ i ≫ t)
    (hg : pushoutOverlap w e d = γ)
    (A : RelativeDmCotangentPresentation q) (B : RelativeDmCotangentPresentation j)
    (C : RelativeDmCotangentPresentation (f ≫ q)) (D : RelativeDmCotangentPresentation i)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing R(U))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing R(T))))] :
    let F := dmStackDerivedPullback f hU hT
    let L := A.cotangentObject hU hS
    let M := C.cotangentObject hT hS
    let x := (RelativeDmCotangentDescent hU hU hS hV q j (𝟙 R(U)) v
      (λ_ q ≪≫ e.symm) A B).val
    let y := (RelativeDmCotangentDescent hU hT hV hW j i f b (eqToIso w) B D).val
    let z := (RelativeDmCotangentDescent hU hT hS hS q (f ≫ q) f (𝟙 R(S))
      (ρ_ (f ≫ q)).symm A C).val
    let r := (RelativeDmCotangentDescent hT hT hS hW (f ≫ q) i (𝟙 R(T)) t
      (λ_ (f ≫ q) ≪≫ γ) C D).val
    F.map ((dmDerivedPullbackIdentityIso U hU).inv.app L ≫ x) ≫ y =
      z ≫ (dmDerivedPullbackIdentityIso T hT).inv.app M ≫ r := by
  intro F L M x y z r
  let c := dmDerivedPullbackCompIso (𝟙 R(U)) f hU hU hT
  let c' := dmDerivedPullbackCompIso f (𝟙 R(T)) hU hT hT
  let θ := dmEtaleDerivedTwoMorphism hU hT (ρ_ f ≪≫ (λ_ f).symm)
  let a := dmDerivedPullbackIdentityIso U hU
  let p := dmDerivedPullbackIdentityIso T hT
  let G := dmStackDerivedPullback (𝟙 R(T)) hT hT
  have H : c.hom.app L ≫ F.map x ≫ y = θ.hom.app L ≫ c'.hom.app L ≫ G.map z ≫ r :=
    relativeDmCotangentDescent_comp_eq_comp hU hU hT hT hS hV hS hW
      (f := q) (f₁ := j) (f₂ := f ≫ q) (f₃ := i)
      (g₁ := 𝟙 R(U)) (k₁ := f) (g₂ := f) (k₂ := 𝟙 R(T))
      (h₁ := v) (l₁ := b) (h₂ := 𝟙 R(S)) (l₂ := t)
      (e₁ := λ_ q ≪≫ e.symm) (e₁' := eqToIso w)
      (e₂ := (ρ_ (f ≫ q)).symm) (e₂' := λ_ (f ≫ q) ≪≫ γ)
      (ρ_ f ≪≫ (λ_ f).symm) (d ≪≫ (ρ_ t).symm) (pushoutOverlap_paste w e d γ hg) A B C D
  have K : c.inv.app L ≫ θ.hom.app L ≫ c'.hom.app L =
      F.map (a.hom.app L) ≫ p.inv.app (F.obj L) :=
    dmDerivedPullback_rightLeftUnit_app hU hT f L
  have E : F.map x ≫ y = F.map (a.hom.app L) ≫ p.inv.app (F.obj L) ≫ G.map z ≫ r := by
    rw [← Iso.inv_hom_id_app_assoc c L (F.map x ≫ y), H,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, Category.assoc (c.inv.app L), K]
    simp only [Category.assoc]
  have hn : p.inv.app (F.obj L) ≫ G.map z = z ≫ p.inv.app M := (p.inv.naturality z).symm
  change F.map (a.inv.app L ≫ x) ≫ y = z ≫ p.inv.app M ≫ r
  rw [Functor.map_comp, Category.assoc, E, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, F.map_id, Category.id_comp, ← Category.assoc,
    hn, Category.assoc]

end HodgeAtoms.Stack
