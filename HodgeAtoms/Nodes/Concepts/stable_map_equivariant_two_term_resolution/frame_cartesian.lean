module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms

/-- Whiskering a classifying cell on a test stack, with endpoints expressed as vertical composites. -/
def frameWhisker {Y Z : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    (s : StackInGroupoids.Hom Z Y) {u v : Y.toSchPseudofunctor ⟶ B} (α : u ⟶ v) :
    Quiver.Hom (V := Z.toSchPseudofunctor ⟶ B) (s.vcomp u) (s.vcomp v) :=
  Pseudofunctor.StrongTrans.whiskerLeft s α

/-- Contravariant transport on the pullbacks of a module along arrows between their classifying maps, functorial and compatible with further base change. -/
structure FrameCartesianTransport {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    (hX : IsDeligneMumford X) (z : X.toSchPseudofunctor ⟶ B)
    (A : DifferentialStackModules X) where
  map : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (i j : StackInGroupoids.Hom Y X),
    (Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z)) →
    ((dmModulePullback j hX hY).obj A ⟶ (dmModulePullback i hX hY).obj A)
  id : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom Y X), map hY i i (𝟙 _) = 𝟙 _
  comp : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (i j k : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (β : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (j.vcomp z) (k.vcomp z)),
    map hY i k (α ≫ β) = map hY j k β ≫ map hY i j α
  pull : ∀ {Y Z : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (s : StackInGroupoids.Hom Z Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z)),
    dmModulePullbackHom s hZ hY hX (map hY i j α) =
      map hZ (s.vcomp i) (s.vcomp j)
        (eqToHom (strongTrans_vcomp_assoc s i z) ≫
          frameWhisker s α ≫
          eqToHom (strongTrans_vcomp_assoc s j z).symm)

variable {X Y Z : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {hX : IsDeligneMumford X} {z : X.toSchPseudofunctor ⟶ B}
    {A : DifferentialStackModules X} (d : FrameCartesianTransport hX z A)

set_option backward.isDefEq.respectTransparency false in
/-- Transport along a cell which becomes an identity on restriction induces the identity on the restricted module. -/
theorem frameTransportUnit
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (s : StackInGroupoids.Hom Z Y) (i j : StackInGroupoids.Hom Y X)
    (k : StackInGroupoids.Hom Z X) (hi : k = s.vcomp i) (hj : s.vcomp j = k)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (h : frameWhisker s α =
      eqToHom (C := Z.toSchPseudofunctor ⟶ B) (show s.vcomp (i.vcomp z) = s.vcomp (j.vcomp z) by
        rw [← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc, hj, ← hi])) :
    HEq (dmModulePullbackHom s hZ hY hX (d.map hY i j α))
      (𝟙 ((dmModulePullback k hX hZ).obj A)) := by
  have aux (u v : StackInGroupoids.Hom Z X) (a : k = u) (b : v = k)
      (e : u.vcomp z = v.vcomp z) :
      HEq (d.map hZ u v (eqToHom e)) (𝟙 ((dmModulePullback k hX hZ).obj A)) := by
    subst u v
    simp [d.id]
  rw [d.pull,h]
  simp only [eqToHom_trans]
  exact aux _ _ hi hj _

set_option backward.isDefEq.respectTransparency false in
/-- Contravariant transport reverses a triangle whose vertices are identified by equalities. -/
theorem frameTransportTriangleHEq
    (hZ : IsDeligneMumford Z) (u v w x y t : StackInGroupoids.Hom Z X)
    (a : u = y) (c : v = x) (e : w = t)
    (l : Quiver.Hom (V := Z.toSchPseudofunctor ⟶ B) (u.vcomp z) (v.vcomp z))
    (p : Quiver.Hom (V := Z.toSchPseudofunctor ⟶ B) (w.vcomp z) (x.vcomp z))
    (q : Quiver.Hom (V := Z.toSchPseudofunctor ⟶ B) (y.vcomp z) (t.vcomp z))
    (L : (dmModulePullback v hX hZ).obj A ⟶ (dmModulePullback u hX hZ).obj A)
    (P : (dmModulePullback x hX hZ).obj A ⟶ (dmModulePullback w hX hZ).obj A)
    (Q : (dmModulePullback t hX hZ).obj A ⟶ (dmModulePullback y hX hZ).obj A)
    (hL : L = d.map hZ u v l) (hP : P = d.map hZ w x p) (hQ : Q = d.map hZ y t q)
    (hl : l = eqToHom (C := Z.toSchPseudofunctor ⟶ B) (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k z) a) ≫ q ≫
       eqToHom (C := Z.toSchPseudofunctor ⟶ B) (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k z) e.symm) ≫ p ≫
       eqToHom (C := Z.toSchPseudofunctor ⟶ B) (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k z) c.symm)) :
    HEq L (P ≫ eqToHom (congrArg (fun k => (dmModulePullback k hX hZ).obj A) e) ≫ Q) := by
  subst y x t
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id] at hl
  simp only [eqToHom_refl,Category.id_comp,heq_eq_eq]
  exact hL.trans ((congrArg (d.map hZ u v) hl).trans ((d.comp hZ u w v q p).trans
    (congrArg₂ (fun f g => f ≫ g) hP.symm hQ.symm)))

set_option backward.isDefEq.respectTransparency false in
/-- Changing representatives of the vertices of a commuting triangle preserves its equation. -/
theorem frameTransportFaces
    {I C : Type*} [Category* C] (f : I → C)
    (u v w x y t : I) (a : u = y) (c : v = x) (e : w = t)
    {U V W X Y T : C} (hu : f u = U) (hv : f v = V) (hw : f w = W)
    (hx : f x = X) (hy : f y = Y) (ht : f t = T)
    (l : U ⟶ V) (p : W ⟶ X) (q : Y ⟶ T)
    (h₁ : U = Y) (h₂ : T = W) (h₃ : X = V)
    (hl : l = eqToHom h₁ ≫ q ≫ eqToHom h₂ ≫ p ≫ eqToHom h₃) :
    eqToHom hu ≫ l ≫ eqToHom hv.symm =
      eqToHom (congrArg f a) ≫ (eqToHom hy ≫ q ≫ eqToHom ht.symm) ≫
        eqToHom (congrArg f e.symm) ≫ (eqToHom hw ≫ p ≫ eqToHom hx.symm) ≫
        eqToHom (congrArg f c.symm) := by
  rw [hl]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A triangle of classifying cells after base change gives the reversed triangle on the pulled back module. -/
theorem frameTransportTriangle
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (i j : StackInGroupoids.Hom Y X)
    (m b r : StackInGroupoids.Hom Z Y)
    (hm : m.vcomp i = r.vcomp i) (ha : m.vcomp j = b.vcomp j) (hb : b.vcomp i = r.vcomp j)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (v : (dmModulePullback j hX hY).obj A ⟶ (dmModulePullback i hX hY).obj A)
    (hv : v = d.map hY i j α)
    {e₁ : m.vcomp (i.vcomp z) = r.vcomp (i.vcomp z)}
    {e₂ : r.vcomp (j.vcomp z) = b.vcomp (i.vcomp z)}
    {e₃ : b.vcomp (j.vcomp z) = m.vcomp (j.vcomp z)}
    (h : frameWhisker m α =
      eqToHom (C := Z.toSchPseudofunctor ⟶ B) e₁ ≫
      frameWhisker r α ≫
      eqToHom (C := Z.toSchPseudofunctor ⟶ B) e₂ ≫ frameWhisker b α ≫ eqToHom (C := Z.toSchPseudofunctor ⟶ B) e₃) :
    HEq (dmModulePullbackHom m hZ hY hX v)
      (dmModulePullbackHom b hZ hY hX v ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hZ).obj A) hb) ≫
        dmModulePullbackHom r hZ hY hX v) := by
  have face (s : StackInGroupoids.Hom Z Y) :
      dmModulePullbackHom s hZ hY hX v =
        d.map hZ (s.vcomp i) (s.vcomp j)
          (eqToHom (strongTrans_vcomp_assoc s i z) ≫
            frameWhisker s α ≫
            eqToHom (strongTrans_vcomp_assoc s j z).symm) :=
    (congrArg (fun l => dmModulePullbackHom s hZ hY hX (p := j) (q := i)
      (M := A) (N := A) l) hv).trans (d.pull hY hZ s i j α)
  refine frameTransportTriangleHEq d hZ _ _ _ _ _ _ hm ha hb _ _ _ _ _ _
    (face m) (face b) (face r) ?_
  exact frameTransportFaces (C := Z.toSchPseudofunctor ⟶ B)
    (fun k : StackInGroupoids.Hom Z X => k.vcomp z)
    (m.vcomp i) (m.vcomp j) (b.vcomp i) (b.vcomp j) (r.vcomp i) (r.vcomp j) hm ha hb
    (strongTrans_vcomp_assoc m i z) (strongTrans_vcomp_assoc m j z)
    (strongTrans_vcomp_assoc b i z) (strongTrans_vcomp_assoc b j z)
    (strongTrans_vcomp_assoc r i z) (strongTrans_vcomp_assoc r j z)
    (frameWhisker m α)
    (frameWhisker b α)
    (frameWhisker r α)
    e₁ e₂ e₃ h

set_option backward.isDefEq.respectTransparency false in
/-- If a whiskered isomorphism is a transported identity then so is its inverse. -/
theorem frameTransportInverse
    (s : StackInGroupoids.Hom Z Y) {i j : Y.toSchPseudofunctor ⟶ B}
    (α : i ≅ j) (e : s.vcomp i = s.vcomp j)
    (h : Pseudofunctor.StrongTrans.whiskerLeft s α.hom =
      eqToHom (C := Z.toSchPseudofunctor ⟶ B) e) :
    Pseudofunctor.StrongTrans.whiskerLeft s α.inv =
      eqToHom (C := Z.toSchPseudofunctor ⟶ B) e.symm := by
  have h₁ : (s ◁ α.hom) ≫ (s ◁ α.inv) = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp,α.hom_inv_id,Bicategory.whiskerLeft_id]
  change Pseudofunctor.StrongTrans.whiskerLeft s α.hom ≫
    Pseudofunctor.StrongTrans.whiskerLeft s α.inv = 𝟙 _ at h₁
  rw [h] at h₁
  exact (cancel_epi (eqToHom (C := Z.toSchPseudofunctor ⟶ B) e)).mp
    (h₁.trans (by simp; rfl))

set_option backward.isDefEq.respectTransparency false in
/-- Transport maps of mutually inverse classifying isomorphisms give mutually inverse module maps. -/
theorem frameCartesianIso
    (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (α : Iso (C := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z)) :
    ∃ u : (dmModulePullback i hX hY).obj A ≅ (dmModulePullback j hX hY).obj A,
      u.hom = d.map hY j i α.inv ∧ u.inv = d.map hY i j α.hom := by
  refine ⟨⟨d.map hY j i α.inv,d.map hY i j α.hom,?_,?_⟩,rfl,rfl⟩
  · rw [← d.comp,α.hom_inv_id,d.id]
  · rw [← d.comp,α.inv_hom_id,d.id]

set_option backward.isDefEq.respectTransparency false in
/-- The module isomorphism obtained from classifying transport satisfies the action cocycle by the multiplication law on the classifying isomorphism. -/
theorem frameTransportCocycleLaw
    {S : Scheme.{0}} {t : StackInGroupoids.Hom X (schemeStack S)} {T : Over S} [GrpObj T]
    (hM : IsDeligneMumford X) (a : DmStackGroupAction (G := T) X t)
    (hG : IsDeligneMumford (groupSchemeActionProduct T ⟨X,t⟩).X)
    (ht : IsDeligneMumford (tripDom (G := T) t))
    (z₀ : X.toSchPseudofunctor ⟶ B)
    (α : Quiver.Hom (V := (groupSchemeActionProduct T ⟨X,t⟩).X.toSchPseudofunctor ⟶ B)
      ((groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩).vcomp z₀) (a.smul.vcomp z₀))
    {F : DifferentialStackModules X} (c : FrameCartesianTransport hM z₀ F)
    (u : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) hM hG).obj F ≅
      (dmModulePullback a.smul hM hG).obj F)
    (hv : u.inv = c.map hG (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) a.smul α)
    {e₁ : a.mulWhisker.vcomp ((groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩).vcomp z₀) =
      a.faceDrop.vcomp ((groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩).vcomp z₀)}
    {e₂ : a.faceDrop.vcomp (a.smul.vcomp z₀) =
      (a.assoc.vcomp a.actWhisker).vcomp ((groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩).vcomp z₀)}
    {e₃ : (a.assoc.vcomp a.actWhisker).vcomp (a.smul.vcomp z₀) =
      a.mulWhisker.vcomp (a.smul.vcomp z₀)}
    (h : frameWhisker a.mulWhisker α =
      eqToHom (C := (tripDom (G := T) t).toSchPseudofunctor ⟶ B) e₁ ≫
      frameWhisker a.faceDrop α ≫
      eqToHom (C := (tripDom (G := T) t).toSchPseudofunctor ⟶ B) e₂ ≫
      frameWhisker (a.assoc.vcomp a.actWhisker) α ≫
      eqToHom (C := (tripDom (G := T) t).toSchPseudofunctor ⟶ B) e₃) :
    twoTermCocycleLaw S T hM a hG ht u := by
  refine twoTermCocycleLaw_of_pullbackHom_heq hM a hG ht u rfl rfl rfl rfl rfl
    (equivariantLinearization_hbq S T a) (θ := u.inv) HEq.rfl ?_
  exact frameTransportTriangle (X := X) (Y := (groupSchemeActionProduct T ⟨X,t⟩).X)
    (Z := tripDom (G := T) t) (B := B)
    (A := F) (z := z₀) c hG ht (groupSchemeActionProjectionPseudofunctor T ⟨X,t⟩) a.smul
    a.mulWhisker (a.assoc.vcomp a.actWhisker) a.faceDrop
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) a.mul_smul
    (equivariantLinearization_hbq S T a) α u.inv hv h

set_option backward.isDefEq.respectTransparency false in
/-- Contravariant transport of a module along isomorphisms of the classified torsor induces a linearization for the acting group. -/
theorem frameTransportLinearization
    {S : Scheme.{0}} {M : StackOver S} {T : Over S} [GrpObj T]
    (hM : IsDeligneMumford M.X) (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {F : DifferentialStackModules M.X} (c : FrameCartesianTransport hM fr.g.left F) :
    ∃ l : DmStackModuleLinearization S T hM a hG ht F, l.lin.hom =
      c.map hG a.smul (groupSchemeActionProjectionPseudofunctor T M) fr.lin.inv := by
  let q := groupSchemeActionProjectionPseudofunctor T M
  obtain ⟨u,hu,hv⟩ := frameCartesianIso c hG q a.smul fr.lin
  refine ⟨⟨u,?_,?_⟩,hu⟩
  · apply twoTermUnitLaw_of_pullbackHom_heq_id hM a hG u
    rw [hu]
    exact frameTransportUnit c hG hM a.unitMap a.smul q _ a.one_smul.symm a.unitMap_snd
      fr.lin.inv (frameTransportInverse a.unitMap fr.lin _ fr.unit)
  · exact frameTransportCocycleLaw (X := M.X) (t := M.toBase) hM a hG ht fr.g.left fr.lin.hom c u hv fr.mult

end HodgeAtoms
