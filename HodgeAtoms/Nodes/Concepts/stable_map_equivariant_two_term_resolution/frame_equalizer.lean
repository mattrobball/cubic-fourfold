module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_square

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.comparisons
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

public noncomputable section
open CategoryTheory.Limits

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Two functors preserving an equalizer induce isomorphic equalizers when the two original diagrams are identified by isomorphisms. -/
theorem frameEqualizerIso
    {C D : Type*} [Category C] [Category D] (P A : C ⥤ D)
    {X Y Z : C} (q : Z ⟶ X) (f g : X ⟶ Y) (w : q ≫ f = q ≫ g)
    (k : IsLimit (Fork.ofι q w)) [PreservesLimit (parallelPair f g) P]
    [PreservesLimit (parallelPair f g) A]
    (x : P.obj X ≅ A.obj X) (y : P.obj Y ≅ A.obj Y)
    (hf : P.map f ≫ y.hom = x.hom ≫ A.map f)
    (hg : P.map g ≫ y.hom = x.hom ≫ A.map g) :
    ∃ z : P.obj Z ≅ A.obj Z, P.map q ≫ x.hom = z.hom ≫ A.map q := by
  have p := isLimitForkMapOfIsLimit P w k
  have a := isLimitForkMapOfIsLimit A w k
  have : Mono (P.map q) := mono_of_isLimit_fork p
  have : Mono (A.map q) := mono_of_isLimit_fork a
  obtain ⟨u,hu⟩ := Fork.IsLimit.lift' a (P.map q ≫ x.hom) (by
    rw [Category.assoc, Category.assoc, ← hf, ← hg, ← Category.assoc, ← Category.assoc,
      ← P.map_comp, ← P.map_comp, w])
  obtain ⟨v,hv⟩ := Fork.IsLimit.lift' p (A.map q ≫ x.inv) (by
    rw [← cancel_mono y.hom]
    simp only [Category.assoc, hf, hg, x.inv_hom_id_assoc, ← A.map_comp, w])
  change u ≫ A.map q = P.map q ≫ x.hom at hu
  change v ≫ P.map q = A.map q ≫ x.inv at hv
  refine ⟨⟨u,v,?_,?_⟩,hu.symm⟩
  · rw [← cancel_mono (P.map q), Category.assoc, hv, ← Category.assoc, hu]
    simp
  · rw [← cancel_mono (A.map q), Category.assoc, hu, ← Category.assoc, hv]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- An identity law for a square over equal indices restricts to the source when the vertical map at the common index is monic. -/
theorem unitLawAlongMono
    {C D : Type*} [Category C] [Category D] {I : Type*} (U : I → C ⥤ D)
    {B F : C} (q : B ⟶ F) {i j k : I} (hi : k = i) (hj : j = k)
    [Mono ((U k).map q)] {x : (U i).obj B ⟶ (U j).obj B} {y : (U i).obj F ⟶ (U j).obj F}
    (h : CommSq ((U i).map q) x y ((U j).map q)) (hy : HEq y (𝟙 ((U k).obj F))) :
    HEq x (𝟙 ((U k).obj B)) := by
  subst i j
  apply heq_of_eq
  rw [← cancel_mono ((U k).map q), ← h.w, eq_of_heq hy, Category.id_comp, Category.comp_id]

variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {t : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X t)
    (hp : IsDeligneMumford (groupSchemeActionProduct G ⟨X,t⟩).X)
    (ht : IsDeligneMumford (tripDom (G := G) t))

set_option backward.isDefEq.respectTransparency false in
/-- Equality of the upper arrows of two pullback squares follows from equality on the target modules when the common outgoing vertical map is monic. -/
theorem cocycleLawAlongMono {T : StackInGroupoids.{0}} (hu : IsDeligneMumford T)
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) {i j k r : StackInGroupoids.Hom T X}
    (jr : j = r) (ik : i = k)
    {x : (dmModulePullback i hX hu).obj B ⟶ (dmModulePullback j hX hu).obj B}
    {x' : (dmModulePullback i hX hu).obj F ⟶ (dmModulePullback j hX hu).obj F}
    {y : (dmModulePullback k hX hu).obj B ⟶ (dmModulePullback r hX hu).obj B}
    {y' : (dmModulePullback k hX hu).obj F ⟶ (dmModulePullback r hX hu).obj F}
    (hx : CommSq ((dmModulePullback i hX hu).map q) x x' ((dmModulePullback j hX hu).map q))
    (hy : CommSq ((dmModulePullback k hX hu).map q) y y' ((dmModulePullback r hX hu).map q))
    [Mono ((dmModulePullback r hX hu).map q)] (h : HEq x' y') : HEq x y := by
  subst j k
  apply heq_of_eq
  rw [← cancel_mono ((dmModulePullback r hX hu).map q), ← hx.w, ← hy.w, eq_of_heq h]

set_option backward.isDefEq.respectTransparency false in
/-- The three pullback faces satisfy the cocycle on a submodule if they do on the ambient module and the inclusion is monic after the last projection. -/
theorem monoFaceMaps {D T : StackInGroupoids.{0}} (hd : IsDeligneMumford D)
    (hu : IsDeligneMumford T) (m c r : StackInGroupoids.Hom T D) (p u : StackInGroupoids.Hom D X)
    (e₁ : m.vcomp p = r.vcomp p) (e₂ : m.vcomp u = c.vcomp u) (e₃ : c.vcomp p = r.vcomp u)
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) [Mono ((dmModulePullback (r.vcomp p) hX hu).map q)]
    (b : (dmModulePullback p hX hd).obj B ≅ (dmModulePullback u hX hd).obj B)
    (f : (dmModulePullback p hX hd).obj F ≅ (dmModulePullback u hX hd).obj F)
    (h : CommSq ((dmModulePullback p hX hd).map q) b.hom f.hom ((dmModulePullback u hX hd).map q))
    (hb : HEq (dmModulePullbackHom m hu hd hX f.inv)
      (dmModulePullbackHom c hu hd hX f.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj F) e₃) ≫
        dmModulePullbackHom r hu hd hX f.inv)) :
    HEq (dmModulePullbackHom m hu hd hX b.inv)
      (dmModulePullbackHom c hu hd hX b.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj B) e₃) ≫
        dmModulePullbackHom r hu hd hX b.inv) := by
  have hi := h.vert_inv
  have x := dmModulePullbackHom_naturality m hu hd hX q _ _ hi
  have y := dmModulePullbackHom_naturality c hu hd hX q _ _ hi
  have z := dmModulePullbackHom_naturality r hu hd hX q _ _ hi
  have w := dmPullbackTransportSquare hX hu q e₃
  exact cocycleLawAlongMono hX hu q e₁ e₂ x (y.vert_comp (w.vert_comp z)) hb


set_option backward.isDefEq.respectTransparency false in
/-- An intertwining isomorphism on a submodule gives a linearization if the inclusion remains monic after the projection from the triple product. -/
theorem dmLinearizationOfMono
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) [Mono q]
    [Mono ((dmModulePullback (a.faceDrop.vcomp
      (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩)) hX ht).map q)]
    (b : DmStackModuleLinearization S G hX a hp ht F) :
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp
    let A := dmModulePullback a.smul hX hp
    ∀ f : P.obj B ≅ A.obj B, P.map q ≫ b.lin.hom = f.hom ≫ A.map q →
      Nonempty (DmStackModuleLinearization S G hX a hp ht B) := by
  intro P A f hq
  have h : CommSq (P.map q) f.hom b.lin.hom (A.map q) := ⟨hq⟩
  refine ⟨⟨f,?_,?_⟩⟩
  · let I := dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX
    have : Mono (I.map q) := by
      let e := dmModulePullbackId hX
      have he := e.hom.naturality q
      rw [Functor.id_map] at he
      change I.map q ≫ e.hom.app F = e.hom.app B ≫ q at he
      exact mono_of_mono_fac he
    apply twoTermUnitLaw_of_pullbackHom_heq_id hX a hp f
    exact unitLawAlongMono (fun k : StackInGroupoids.Hom X X => dmModulePullback k hX hX)
      q a.unitMap_snd.symm a.one_smul (dmModulePullbackHom_naturality a.unitMap hX hp hX q _ _ h)
      (twoTermUnitLaw_pullbackHom hX a hp b.lin b.unit)
  · refine twoTermCocycleLaw_of_pullbackHom_heq hX a hp ht f rfl rfl rfl rfl rfl
      (equivariantLinearization_hbq S G a) (θ := f.inv) HEq.rfl ?_
    exact monoFaceMaps hX hp ht a.mulWhisker (a.assoc.vcomp a.actWhisker) a.faceDrop
      (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) a.smul
      (a.mulWhisker_snd.trans a.faceDrop_snd.symm) a.mul_smul (equivariantLinearization_hbq S G a)
      q f b.lin h
      (twoTermCocycleLaw_pullbackHom hX a hp ht b.lin rfl rfl rfl rfl rfl
        (equivariantLinearization_hbq S G a) (θ := b.lin.inv) HEq.rfl b.cocycle)

set_option backward.isDefEq.respectTransparency false in
/-- The equalizer of two intertwining arrows of linearized stack modules admits a linearization when the projection and action preserve the equalizer and the inclusion stays monic under the triple projection. -/
theorem dmLinearizedEqualizer
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) [Mono q]
    [Mono ((dmModulePullback (a.faceDrop.vcomp
      (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩)) hX ht).map q)]
    {Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (f g : F ⟶ Y) (w : q ≫ f = q ≫ g) (k : IsLimit (Fork.ofι q w))
    (b : DmStackModuleLinearization S G hX a hp ht F)
    (y : DmStackModuleLinearization S G hX a hp ht Y) :
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp
    let A := dmModulePullback a.smul hX hp
    PreservesLimit (parallelPair f g) P → PreservesLimit (parallelPair f g) A →
    P.map f ≫ y.lin.hom = b.lin.hom ≫ A.map f →
    P.map g ≫ y.lin.hom = b.lin.hom ≫ A.map g →
    Nonempty (DmStackModuleLinearization S G hX a hp ht B) := by
  intro P A hp' ha hf hg
  obtain ⟨z,hz⟩ := frameEqualizerIso P A q f g w k b.lin y.lin hf hg
  exact dmLinearizationOfMono hX a hp ht q b z hz

end HodgeAtoms
