module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pairing
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pairing_face


public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.MonoidalCategory CategoryTheory.ExactPairing
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms


unseal dmModulePullback in
/-- The canonical strong monoidal structure on the module pullback of a morphism of Deligne–Mumford stacks, induced by the module pullback and direct image adjunction. -/
@[instance_reducible] def framePullbackMonoidal {X Y : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    (dmModulePullback f hX hY).Monoidal :=
  Sheaf.modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism f hX hY)

attribute [local instance] framePullbackMonoidal


/-- Evaluation transported along a stack morphism by the strong monoidal structure of étale module pullback. -/
def framePullbackEvaluation {X Y : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (p : B ⊗ A ⟶ 𝟙_ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :
    (dmModulePullback f hX hY).obj B ⊗ (dmModulePullback f hX hY).obj A ⟶
      𝟙_ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :=
  μ (dmModulePullback f hX hY) B A ≫ (dmModulePullback f hX hY).map p ≫ η (dmModulePullback f hX hY)

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism in the second variable of a pulled-back exact pairing allows cancellation in the first variable. -/
theorem framePairingCancelPullback {X Y : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    [ExactPairing A B]
    {U V : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))}
    (u : U ⟶ (dmModulePullback f hX hY).obj A) [IsIso u]
    (v w : V ⟶ (dmModulePullback f hX hY).obj B)
    (h : (v ⊗ₘ u) ≫ framePullbackEvaluation f hX hY (ε_ A B) =
      (w ⊗ₘ u) ≫ framePullbackEvaluation f hX hY (ε_ A B)) : v = w := by
  let F := dmModulePullback f hX hY
  let : ExactPairing (F.obj A) (F.obj B) := F.mapExactPairing A B
  apply framePairingCancel (Y := F.obj A) (B := F.obj B) u
  rw [Functor.mapExactPairing_evaluation]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- For two equal stack morphisms, the pullback comparison preserves the transported evaluation pairing. -/
theorem framePairingCongr
    {X Y : StackInGroupoids.{0}} {f g : StackInGroupoids.Hom Y X}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (w : f = g)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))} (p : B ⊗ A ⟶ 𝟙_ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :
    let θ := dmModulePullbackCongr hX hY w
    (θ.hom.app B ⊗ₘ θ.hom.app A) ≫ framePullbackEvaluation g hX hY (p) =
      framePullbackEvaluation f hX hY (p) := by
  subst g
  simp [dmModulePullbackCongr]

set_option backward.isDefEq.respectTransparency false in
/-- An evaluation-compatible pair of maps on two pullbacks remains compatible after pulling back along a third stack morphism and applying the canonical composition comparisons. -/
theorem framePairingPullbackFace
    {X Y Z : StackInGroupoids.{0}} (f g : StackInGroupoids.Hom Y X)
    (s : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))} (p : B ⊗ A ⟶ 𝟙_ (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    {v : (dmModulePullback f hX hY).obj B ⟶ (dmModulePullback g hX hY).obj B}
    {u : (dmModulePullback f hX hY).obj A ⟶ (dmModulePullback g hX hY).obj A}
    (h : (v ⊗ₘ u) ≫ framePullbackEvaluation g hX hY (p) = framePullbackEvaluation f hX hY (p)) :
    let θ := dmModulePullbackComp s f hZ hY hX
    let σ := dmModulePullbackComp s g hZ hY hX
    let P := dmModulePullback s hY hZ
    ((θ.inv.app B ≫ P.map v ≫ σ.hom.app B) ⊗ₘ (θ.inv.app A ≫ P.map u ≫ σ.hom.app A)) ≫
      framePullbackEvaluation (s.vcomp g) hX hZ (p) = framePullbackEvaluation (s.vcomp f) hX hZ (p) := by
  intro θ σ P
  have : NatTrans.IsMonoidal θ.hom := (dmModulePullbackComp_exists s f hZ hY hX).choose_spec.1
  have : NatTrans.IsMonoidal σ.hom := (dmModulePullbackComp_exists s g hZ hY hX).choose_spec.1
  unfold framePullbackEvaluation at h ⊢
  exact framePairingFace θ σ p h

set_option backward.isDefEq.respectTransparency false in
/-- Pulling an evaluation-compatible pair back along a common section gives the identity on the dual if it gives the identity on the original object. -/
theorem framePairingUnitComposite
    {X Y : StackInGroupoids.{0}} (q f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford Y)
    (s : StackInGroupoids.Hom X Y)
    (hs : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = s.vcomp q)
    (hf : s.vcomp f = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    [ExactPairing A B]
    (u : (dmModulePullback q hX hP).obj A ≅ (dmModulePullback f hX hP).obj A) (v : (dmModulePullback q hX hP).obj B ≅ (dmModulePullback f hX hP).obj B)
    (h : (v.hom ⊗ₘ u.hom) ≫ framePullbackEvaluation f hX hP (ε_ A B) = framePullbackEvaluation q hX hP (ε_ A B))
    (hu : (dmModulePullbackId hX).inv.app A ≫
      (dmModulePullbackCongr hX hX hs).hom.app A ≫
      (dmModulePullbackComp s q hX hP hX).inv.app A ≫
      (dmModulePullback s hP hX).map u.hom ≫
      (dmModulePullbackComp s f hX hP hX).hom.app A ≫
      (dmModulePullbackCongr hX hX hf).hom.app A ≫
      (dmModulePullbackId hX).hom.app A = 𝟙 A) :
    (dmModulePullbackId hX).inv.app B ≫
      (dmModulePullbackCongr hX hX hs).hom.app B ≫
      (dmModulePullbackComp s q hX hP hX).inv.app B ≫
      (dmModulePullback s hP hX).map v.hom ≫
      (dmModulePullbackComp s f hX hP hX).hom.app B ≫
      (dmModulePullbackCongr hX hX hf).hom.app B ≫
      (dmModulePullbackId hX).hom.app B = 𝟙 B := by
  let θ := dmModulePullbackId hX
  have : NatTrans.IsMonoidal θ.hom := (dmModulePullbackId_exists hX).choose_spec.1
  have idh : (θ.hom.app B ⊗ₘ θ.hom.app A) ≫ ε_ A B =
      framePullbackEvaluation (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX (ε_ A B) := by
    simpa [framePullbackEvaluation] using framePairingNat θ.hom (ε_ A B)
  have h₁ := framePairingInverse (θ.app B) (θ.app A) idh
  have h₂ := framePairingCongr hX hX hs (ε_ A B)
  have h₃ := framePairingPullbackFace q f s hX hP hX (ε_ A B) (u := u.hom) (v := v.hom) h
  have h₄ := framePairingCongr hX hX hf (ε_ A B)
  have e₄ := framePairingComp h₄ idh
  have e₃ := framePairingComp h₃ e₄
  have e₂ := framePairingComp h₂ e₃
  have hp := framePairingComp h₁ e₂
  dsimp only [Iso.app_hom, Iso.app_inv, θ] at hp
  simp only [Category.assoc] at hp
  rw [hu] at hp
  apply framePairingCancel (B := B) (𝟙 A)
  simpa using hp

set_option backward.isDefEq.respectTransparency false in
/-- Two paths through three pullback faces agree on a right dual when they agree on the original object and preserve evaluation. -/
theorem framePairingCocycleComposite
    {X Y Z : StackInGroupoids.{0}} (q f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford Y)
    (hD : IsDeligneMumford Z) (m b r : StackInGroupoids.Hom Z Y)
    (hm : m.vcomp q = r.vcomp q) (ha : m.vcomp f = b.vcomp f) (hb : b.vcomp q = r.vcomp f)
    {A B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    [ExactPairing A B]
    (u : (dmModulePullback q hX hP).obj A ≅ (dmModulePullback f hX hP).obj A) (v : (dmModulePullback q hX hP).obj B ≅ (dmModulePullback f hX hP).obj B)
    (h : (v.hom ⊗ₘ u.hom) ≫ framePullbackEvaluation f hX hP (ε_ A B) = framePullbackEvaluation q hX hP (ε_ A B))
    (hu : (dmModulePullbackComp m f hD hP hX).inv.app A ≫
      (dmModulePullback m hP hD).map u.inv ≫
      (dmModulePullbackComp m q hD hP hX).hom.app A ≫
      (dmModulePullbackCongr hX hD hm).hom.app A =
    ((dmModulePullbackCongr hX hD ha).hom.app A ≫
      (dmModulePullbackComp b f hD hP hX).inv.app A ≫
      (dmModulePullback b hP hD).map u.inv ≫
      (dmModulePullbackComp b q hD hP hX).hom.app A) ≫
    (dmModulePullbackCongr hX hD hb).hom.app A ≫
    (dmModulePullbackComp r f hD hP hX).inv.app A ≫
      (dmModulePullback r hP hD).map u.inv ≫
      (dmModulePullbackComp r q hD hP hX).hom.app A) :
    (dmModulePullbackComp m f hD hP hX).inv.app B ≫
      (dmModulePullback m hP hD).map v.inv ≫
      (dmModulePullbackComp m q hD hP hX).hom.app B ≫
      (dmModulePullbackCongr hX hD hm).hom.app B =
    ((dmModulePullbackCongr hX hD ha).hom.app B ≫
      (dmModulePullbackComp b f hD hP hX).inv.app B ≫
      (dmModulePullback b hP hD).map v.inv ≫
      (dmModulePullbackComp b q hD hP hX).hom.app B) ≫
    (dmModulePullbackCongr hX hD hb).hom.app B ≫
    (dmModulePullbackComp r f hD hP hX).inv.app B ≫
      (dmModulePullback r hP hD).map v.inv ≫
      (dmModulePullbackComp r q hD hP hX).hom.app B := by
  have hi := framePairingInverse v u h
  have face (s : StackInGroupoids.Hom Z
      Y) :=
    framePairingPullbackFace (X := X) (Y := Y)
      (Z := Z) f q
      s hX hP hD (ε_ A B) (u := u.inv) (v := v.inv) hi
  have fm := face m
  have fb := face b
  have fr := face r
  have cm := framePairingCongr hX hD hm (ε_ A B)
  have ca := framePairingCongr hX hD ha (ε_ A B)
  have cb := framePairingCongr hX hD hb (ε_ A B)
  have left := framePairingComp fm cm
  have rb := framePairingComp cb fr
  have ra := framePairingComp fb rb
  have right := framePairingComp ca ra
  simp only [Category.assoc] at hu ⊢ left right
  rw [← hu] at right
  apply framePairingCancelPullback (A := A) (B := B) (r.vcomp q) hX hD
    ((dmModulePullbackComp m f hD hP hX).inv.app A ≫
      (dmModulePullback m hP hD).map u.inv ≫
      (dmModulePullbackComp m q hD hP hX).hom.app A ≫
      (dmModulePullbackCongr hX hD hm).hom.app A)
  exact left.trans right.symm

/-- The sevenfold composite giving a unit equation is invariant under equality of its intermediate objects and heterogeneous equality of its maps. -/
theorem frameUnitEquationCongr {C : Type*} [Category C]
    {A B D E F G H B' D' E' F' G' H' : C}
    {i : A ⟶ B} {j : B ⟶ D} {k : D ⟶ E} {l : E ⟶ F}
    {m : F ⟶ G} {n : G ⟶ H} {p : H ⟶ A}
    {i' : A ⟶ B'} {j' : B' ⟶ D'} {k' : D' ⟶ E'} {l' : E' ⟶ F'}
    {m' : F' ⟶ G'} {n' : G' ⟶ H'} {p' : H' ⟶ A}
    (h : i ≫ j ≫ k ≫ l ≫ m ≫ n ≫ p = 𝟙 A)
    (b : B = B') (d : D = D') (e : E = E') (f : F = F') (g : G = G') (a : H = H')
    (hi : HEq i i') (hj : HEq j j') (hk : HEq k k') (hl : HEq l l')
    (hm : HEq m m') (hn : HEq n n') (hp : HEq p p') :
    i' ≫ j' ≫ k' ≫ l' ≫ m' ≫ n' ≫ p' = 𝟙 A := by
  subst b d e f g a
  cases hi
  cases hj
  cases hk
  cases hl
  cases hm
  cases hn
  cases hp
  exact h

/-- A component of an isomorphism of functors is invariant under equalities of the functors, isomorphism and argument. -/
theorem frameComparisonAppHEq {C D : Type*} [Category C] [Category D]
    {F G F' G' : C ⥤ D} {i : F ≅ G} {j : F' ≅ G'} {M N : C}
    (hf : F = F') (hg : G = G') (hij : HEq i j) (hm : M = N) :
    HEq (i.hom.app M) (j.hom.app N) := by
  subst hf hg hm
  cases hij
  rfl

end HodgeAtoms
