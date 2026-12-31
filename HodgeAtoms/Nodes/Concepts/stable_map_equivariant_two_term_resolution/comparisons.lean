module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_square

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {t : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X t)
    (hp : IsDeligneMumford (groupSchemeActionProduct G ⟨X,t⟩).X)
    (ht : IsDeligneMumford (tripDom (G := G) t))

/-- The unit law descends along an intertwining epimorphism of stack modules. -/
theorem dmUnitLawOfEpi
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) [Epi q] (b : DmStackModuleLinearization S G hX a hp ht B) :
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp
    let A := dmModulePullback a.smul hX hp
    ∀ f : P.obj F ≅ A.obj F, P.map q ≫ f.hom = b.lin.hom ≫ A.map q →
      twoTermUnitLaw S G hX a hp f := by
  intro P A f hq
  have h : CommSq (P.map q) b.lin.hom f.hom (A.map q) := ⟨hq⟩
  have : (dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (dmModulePullbackAdj _ hX hX)
  apply twoTermUnitLaw_of_pullbackHom_heq_id hX a hp f
  exact unitLawAlongEpi q (fun k : StackInGroupoids.Hom X X => dmModulePullback k hX hX)
    a.unitMap_snd.symm a.one_smul (dmModulePullbackHom_naturality a.unitMap hX hp hX q _ _ h)
    (twoTermUnitLaw_pullbackHom hX a hp b.lin b.unit)

/-- Transport across an equality of stack maps is natural on module pullbacks. -/
theorem dmPullbackTransportSquare {T : StackInGroupoids.{0}} (hu : IsDeligneMumford T)
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) {s t : StackInGroupoids.Hom T X} (st : s = t) :
    CommSq ((dmModulePullback s hX hu).map q)
      (eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj B) st))
      (eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj F) st))
      ((dmModulePullback t hX hu).map q) := by
  subst t
  exact ⟨by simp⟩

/-- If two squares between pullbacks over equal stack maps agree on the source
of an epimorphism, they agree on its target. -/
theorem cocycleLawAlongEpi {T : StackInGroupoids.{0}} (hu : IsDeligneMumford T)
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) [Epi q] {i j k r : StackInGroupoids.Hom T X}
    (jr : j = r) (ik : i = k)
    {x : (dmModulePullback i hX hu).obj B ⟶ (dmModulePullback j hX hu).obj B}
    {x' : (dmModulePullback i hX hu).obj F ⟶ (dmModulePullback j hX hu).obj F}
    {y : (dmModulePullback k hX hu).obj B ⟶ (dmModulePullback r hX hu).obj B}
    {y' : (dmModulePullback k hX hu).obj F ⟶ (dmModulePullback r hX hu).obj F}
    (hx : CommSq ((dmModulePullback i hX hu).map q) x x' ((dmModulePullback j hX hu).map q))
    (hy : CommSq ((dmModulePullback k hX hu).map q) y y' ((dmModulePullback r hX hu).map q))
    (h : HEq x y) : HEq x' y' := by
  subst j k
  have : (dmModulePullback i hX hu).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (dmModulePullbackAdj i hX hu)
  apply heq_of_eq
  apply (cancel_epi ((dmModulePullback i hX hu).map q)).mp
  exact hx.w.trans ((congrArg (fun a => a ≫ (dmModulePullback r hX hu).map q)
    (eq_of_heq h)).trans hy.w.symm)

/-- The pullback composition equation for three faces descends through
an intertwining epimorphism if the face composites agree. -/
theorem epiFaceMaps {D T : StackInGroupoids.{0}} (hd : IsDeligneMumford D)
    (hu : IsDeligneMumford T) (m c r : StackInGroupoids.Hom T D) (p u : StackInGroupoids.Hom D X)
    (e₁ : m.vcomp p = r.vcomp p) (e₂ : m.vcomp u = c.vcomp u) (e₃ : c.vcomp p = r.vcomp u)
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) [Epi q]
    (b : (dmModulePullback p hX hd).obj B ≅ (dmModulePullback u hX hd).obj B)
    (f : (dmModulePullback p hX hd).obj F ≅ (dmModulePullback u hX hd).obj F)
    (h : CommSq ((dmModulePullback p hX hd).map q) b.hom f.hom ((dmModulePullback u hX hd).map q))
    (hb : HEq (dmModulePullbackHom m hu hd hX b.inv)
      (dmModulePullbackHom c hu hd hX b.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj B) e₃) ≫
        dmModulePullbackHom r hu hd hX b.inv)) :
    HEq (dmModulePullbackHom m hu hd hX f.inv)
      (dmModulePullbackHom c hu hd hX f.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj F) e₃) ≫
        dmModulePullbackHom r hu hd hX f.inv) := by
  have hi := h.vert_inv
  have x := dmModulePullbackHom_naturality m hu hd hX q _ _ hi
  have y := dmModulePullbackHom_naturality c hu hd hX q _ _ hi
  have z := dmModulePullbackHom_naturality r hu hd hX q _ _ hi
  have w := dmPullbackTransportSquare hX hu q e₃
  exact cocycleLawAlongEpi hX hu q e₁ e₂ x (y.vert_comp (w.vert_comp z)) hb

/-- The cocycle law descends along an intertwining epimorphism of stack modules. -/
theorem dmCocycleLawOfEpi
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) [Epi q] (b : DmStackModuleLinearization S G hX a hp ht B) :
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp
    let A := dmModulePullback a.smul hX hp
    ∀ f : P.obj F ≅ A.obj F, P.map q ≫ f.hom = b.lin.hom ≫ A.map q →
      twoTermCocycleLaw S G hX a hp ht f := by
  intro P A f hq
  have h : CommSq (P.map q) b.lin.hom f.hom (A.map q) := ⟨hq⟩
  refine twoTermCocycleLaw_of_pullbackHom_heq hX a hp ht f rfl rfl rfl rfl rfl
    (equivariantLinearization_hbq S G a) (θ := f.inv) HEq.rfl ?_
  exact epiFaceMaps hX hp ht a.mulWhisker (a.assoc.vcomp a.actWhisker) a.faceDrop
    (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) a.smul
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) a.mul_smul (equivariantLinearization_hbq S G a)
    q b.lin f h
    (twoTermCocycleLaw_pullbackHom hX a hp ht b.lin rfl rfl rfl rfl rfl
      (equivariantLinearization_hbq S G a) (θ := b.lin.inv) HEq.rfl b.cocycle)

/-- An isomorphism of action and projection pullbacks compatible with an epimorphism
from a linearized module satisfies both laws of a linearization. -/
theorem dmLinearizationOfEpi
    {B F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (q : B ⟶ F) [Epi q] (b : DmStackModuleLinearization S G hX a hp ht B) :
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp
    let A := dmModulePullback a.smul hX hp
    ∀ f : P.obj F ≅ A.obj F, P.map q ≫ f.hom = b.lin.hom ≫ A.map q →
      ∃ l : DmStackModuleLinearization S G hX a hp ht F, l.lin = f := by
  intro P A f hq
  exact ⟨⟨f, dmUnitLawOfEpi hX a hp ht q b f hq, dmCocycleLawOfEpi hX a hp ht q b f hq⟩,rfl⟩

end HodgeAtoms
