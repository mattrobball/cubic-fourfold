module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

/-- The unit law only depends on the pulled-back isomorphism up to equality of its
endpoints. -/
private theorem unit_law_conjugate {C : Type*} [Category* C] {M x y y' z z' : C}
    (a : M ⟶ x) (b : x ⟶ M) {P : y ⟶ z} {P' : y' ⟶ z'} (hy : y' = y) (hz : z' = z)
    (hP : HEq P' P) (e₁ : x = y) (e₂ : z = x) (e₁' : x = y') (e₂' : z' = x)
    (law : a ≫ eqToHom e₁ ≫ P ≫ eqToHom e₂ ≫ b = 𝟙 M) :
    a ≫ eqToHom e₁' ≫ P' ≫ eqToHom e₂' ≫ b = 𝟙 M := by
  subst hy hz
  cases eq_of_heq hP
  exact law

/-- The cocycle law only depends on its three pulled-back morphisms up to equality of
their endpoints. -/
private theorem cocycle_law_conjugate {C : Type*} [Category* C]
    {x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ y₃ y₄ y₅ : C}
    {X : x₀ ⟶ x₁} {Y : x₃ ⟶ x₄} {Z : x₅ ⟶ x₂} {X' : y₀ ⟶ y₁} {Y' : y₃ ⟶ y₄} {Z' : y₅ ⟶ y₂}
    (h₀ : y₀ = x₀) (h₁ : y₁ = x₁) (h₂ : y₂ = x₂) (h₃ : y₃ = x₃) (h₄ : y₄ = x₄) (h₅ : y₅ = x₅)
    (hX : HEq X' X) (hY : HEq Y' Y) (hZ : HEq Z' Z)
    (c₁ : x₁ = x₂) (c₂ : x₀ = x₃) (c₃ : x₄ = x₅) (d₁ : y₁ = y₂) (d₂ : y₀ = y₃) (d₃ : y₄ = y₅)
    (law : X ≫ eqToHom c₁ = (eqToHom c₂ ≫ Y) ≫ eqToHom c₃ ≫ Z) :
    X' ≫ eqToHom d₁ = (eqToHom d₂ ≫ Y') ≫ eqToHom d₃ ≫ Z' := by
  subst h₀ h₁ h₂ h₃ h₄ h₅
  cases eq_of_heq hX
  cases eq_of_heq hY
  cases eq_of_heq hZ
  exact law

/-- The body of the unit law, at arbitrary maps, passes along a map `k` of its middle stack. -/
theorem dmModulePullback_unitBody_transport {D D' X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hD' : IsDeligneMumford D')
    (k : StackInGroupoids.Hom D' D) (w : StackInGroupoids.Hom X D)
    (w' : StackInGroupoids.Hom X D') (p q : StackInGroupoids.Hom D X)
    (p' q' : StackInGroupoids.Hom D' X)
    (hu : w' ≫ₛ k = w) (hp : p' = k ≫ₛ p) (hq : q' = k ≫ₛ q)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w ≫ₛ p)
    (e₂ : w ≫ₛ q = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (e₁' : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w' ≫ₛ p')
    (e₂' : w' ≫ₛ q' = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback q hX hD).obj M)
    (lin' : (dmModulePullback p' hX hD').obj M ≅ (dmModulePullback q' hX hD').obj M)
    (hlin : HEq lin'.hom (dmModulePullbackHom k hD' hD hX lin.hom))
    (law : (dmModulePullbackId hX).inv.app M ≫
        (dmModulePullbackCongr hX hX e₁).hom.app M ≫
        (dmModulePullbackComp w p hX hD hX).inv.app M ≫
        (dmModulePullback w hD hX).map lin.hom ≫
        (dmModulePullbackComp w q hX hD hX).hom.app M ≫
        (dmModulePullbackCongr hX hX e₂).hom.app M ≫
        (dmModulePullbackId hX).hom.app M = 𝟙 M) :
    (dmModulePullbackId hX).inv.app M ≫
        (dmModulePullbackCongr hX hX e₁').hom.app M ≫
        (dmModulePullbackComp w' p' hX hD' hX).inv.app M ≫
        (dmModulePullback w' hD' hX).map lin'.hom ≫
        (dmModulePullbackComp w' q' hX hD' hX).hom.app M ≫
        (dmModulePullbackCongr hX hX e₂').hom.app M ≫
        (dmModulePullbackId hX).hom.app M = 𝟙 M := by
  have hP := dmModulePullbackHom_heq_of_vcomp_eq hu hX hD' hD hX hp hq hlin
  simp only [dmModulePullbackCongr_hom_app] at law ⊢
  have law₁ : (dmModulePullbackId hX).inv.app M ≫
      eqToHom (congrArg (fun r => (dmModulePullback r hX hX).obj M) e₁) ≫
      dmModulePullbackHom w hX hD hX lin.hom ≫
      eqToHom (congrArg (fun r => (dmModulePullback r hX hX).obj M) e₂) ≫
      (dmModulePullbackId hX).hom.app M = 𝟙 M := by
    simpa only [dmModulePullbackHom_def, Category.assoc] using law
  have goal₁ := unit_law_conjugate _ _
    (congrArg (fun r => (dmModulePullback r hX hX).obj M) (e₁'.symm.trans e₁))
    (congrArg (fun r => (dmModulePullback r hX hX).obj M) (e₂'.trans e₂.symm))
    hP _ _ (congrArg (fun r => (dmModulePullback r hX hX).obj M) e₁')
    (congrArg (fun r => (dmModulePullback r hX hX).obj M) e₂') law₁
  simpa only [dmModulePullbackHom_def, Category.assoc, Functor.id_obj] using goal₁

/-- A pulled-back morphism followed by another, written with `dmModulePullbackHom`. -/
private theorem pullbackHom_comp_right {T D X : StackInGroupoids.{u}} (m : StackInGroupoids.Hom T D)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {p q : StackInGroupoids.Hom D X} {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N)
    {B : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
    (e : (dmModulePullback (m ≫ₛ q) hX hT).obj N ⟶ B) :
    (dmModulePullbackComp m p hT hD hX).inv.app M ≫ (dmModulePullback m hD hT).map lin ≫
        (dmModulePullbackComp m q hT hD hX).hom.app N ≫ e =
      dmModulePullbackHom m hT hD hX lin ≫ e := by
  rw [dmModulePullbackHom_def]
  simp only [Category.assoc]

/-- A morphism followed by a pulled-back one, written with `dmModulePullbackHom`. -/
private theorem pullbackHom_comp_left {T D X : StackInGroupoids.{u}} (m : StackInGroupoids.Hom T D)
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {p q : StackInGroupoids.Hom D X} {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj N)
    {A : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
    (e : A ⟶ (dmModulePullback (m ≫ₛ p) hX hT).obj M) :
    e ≫ (dmModulePullbackComp m p hT hD hX).inv.app M ≫ (dmModulePullback m hD hT).map lin ≫
        (dmModulePullbackComp m q hT hD hX).hom.app N =
      e ≫ dmModulePullbackHom m hT hD hX lin := by
  rw [dmModulePullbackHom_def]

/-- The cocycle law written with pull-backs, pulled back along `k3`. -/
private theorem cocyclePull_pulledBack {T T' D X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (k3 : StackInGroupoids.Hom T' T) (m b r : StackInGroupoids.Hom T D)
    (a q : StackInGroupoids.Hom D X)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (law : dmModulePullbackHom m hT hD hX lin.inv ≫ eqToHom (congrArg (fun s => (dmModulePullback s hX hT).obj M) c₁) =
        (eqToHom (congrArg (fun s => (dmModulePullback s hX hT).obj M) c₂) ≫ dmModulePullbackHom b hT hD hX lin.inv) ≫
          eqToHom (congrArg (fun s => (dmModulePullback s hX hT).obj M) c₃) ≫ dmModulePullbackHom r hT hD hX lin.inv) :
    dmModulePullbackHom k3 hT' hT hX (dmModulePullbackHom m hT hD hX lin.inv) ≫
        eqToHom (congrArg (fun s => (dmModulePullback (k3 ≫ₛ s) hX hT').obj M) c₁) =
      (eqToHom (congrArg (fun s => (dmModulePullback (k3 ≫ₛ s) hX hT').obj M) c₂) ≫
          dmModulePullbackHom k3 hT' hT hX (dmModulePullbackHom b hT hD hX lin.inv)) ≫
        eqToHom (congrArg (fun s => (dmModulePullback (k3 ≫ₛ s) hX hT').obj M) c₃) ≫
        dmModulePullbackHom k3 hT' hT hX (dmModulePullbackHom r hT hD hX lin.inv) := by
  have h := congrArg (dmModulePullbackHom k3 hT' hT hX) law
  rw [dmModulePullbackHom_comp, dmModulePullbackHom_comp, dmModulePullbackHom_comp,
    dmModulePullbackHom_comp, dmModulePullbackHom_eqToHom k3 hT' hT hX c₁ M,
    dmModulePullbackHom_eqToHom k3 hT' hT hX c₂ M,
    dmModulePullbackHom_eqToHom k3 hT' hT hX c₃ M] at h
  exact h

/-- A pulled-back cocycle identity gives the cocycle identity of the pulled-back morphism. -/
private theorem cocyclePull_of_pulledBack {T T' D D' X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hD' : IsDeligneMumford D')
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (k : StackInGroupoids.Hom D' D) (k3 : StackInGroupoids.Hom T' T)
    (m b r : StackInGroupoids.Hom T D) (m' b' r' : StackInGroupoids.Hom T' D')
    (a q : StackInGroupoids.Hom D X) (a' q' : StackInGroupoids.Hom D' X)
    (hs : a' = k ≫ₛ a) (hpr : q' = k ≫ₛ q) (hm : m' ≫ₛ k = k3 ≫ₛ m)
    (hb : b' ≫ₛ k = k3 ≫ₛ b) (hr : r' ≫ₛ k = k3 ≫ₛ r)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    (d₁ : m' ≫ₛ q' = r' ≫ₛ q') (d₂ : m' ≫ₛ a' = b' ≫ₛ a') (d₃ : b' ≫ₛ q' = r' ≫ₛ a')
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (lin' : (dmModulePullback q' hX hD').obj M ≅ (dmModulePullback a' hX hD').obj M)
    (hlin : HEq lin'.inv (dmModulePullbackHom k hD' hD hX lin.inv))
    (pulled : dmModulePullbackHom k3 hT' hT hX (dmModulePullbackHom m hT hD hX lin.inv) ≫
        eqToHom (congrArg (fun s => (dmModulePullback (k3 ≫ₛ s) hX hT').obj M) c₁) =
      (eqToHom (congrArg (fun s => (dmModulePullback (k3 ≫ₛ s) hX hT').obj M) c₂) ≫
          dmModulePullbackHom k3 hT' hT hX (dmModulePullbackHom b hT hD hX lin.inv)) ≫
        eqToHom (congrArg (fun s => (dmModulePullback (k3 ≫ₛ s) hX hT').obj M) c₃) ≫
        dmModulePullbackHom k3 hT' hT hX (dmModulePullbackHom r hT hD hX lin.inv)) :
    dmModulePullbackHom m' hT' hD' hX lin'.inv ≫ eqToHom (congrArg (fun s => (dmModulePullback s hX hT').obj M) d₁) =
        (eqToHom (congrArg (fun s => (dmModulePullback s hX hT').obj M) d₂) ≫ dmModulePullbackHom b' hT' hD' hX lin'.inv) ≫
          eqToHom (congrArg (fun s => (dmModulePullback s hX hT').obj M) d₃) ≫ dmModulePullbackHom r' hT' hD' hX lin'.inv := by
  have face : ∀ (f' : StackInGroupoids.Hom T' D') (f : StackInGroupoids.Hom T D)
      (_h : f' ≫ₛ k = k3 ≫ₛ f) (p : StackInGroupoids.Hom D X)
      (p' : StackInGroupoids.Hom D' X) (_hp : p' = k ≫ₛ p), f' ≫ₛ p' = k3 ≫ₛ (f ≫ₛ p) := by
    intro f' f h p p' hp
    subst hp
    exact (Category.assoc (obj := StackInGroupoids.{u}) f' k p).symm.trans
      ((congrArg (· ≫ₛ p) h).trans (Category.assoc (obj := StackInGroupoids.{u}) k3 f p))
  have transport : ∀ (f' : StackInGroupoids.Hom T' D') (f : StackInGroupoids.Hom T D)
      (_h : f' ≫ₛ k = k3 ≫ₛ f),
      HEq (dmModulePullbackHom f' hT' hD' hX lin'.inv)
        (dmModulePullbackHom k3 hT' hT hX (dmModulePullbackHom f hT hD hX lin.inv)) :=
    fun f' f h =>
      (dmModulePullbackHom_heq_of_vcomp_eq h hT' hD' hD hX hs hpr hlin).trans
        (dmModulePullbackHom_vcomp k3 f hT' hT hD hX lin.inv)
  exact
    cocycle_law_conjugate
      (congrArg (fun s => (dmModulePullback s hX hT').obj M) (face _ _ hm _ _ hs))
      (congrArg (fun s => (dmModulePullback s hX hT').obj M) (face _ _ hm _ _ hpr))
      (congrArg (fun s => (dmModulePullback s hX hT').obj M) (face _ _ hr _ _ hpr))
      (congrArg (fun s => (dmModulePullback s hX hT').obj M) (face _ _ hb _ _ hs))
      (congrArg (fun s => (dmModulePullback s hX hT').obj M) (face _ _ hb _ _ hpr))
      (congrArg (fun s => (dmModulePullback s hX hT').obj M) (face _ _ hr _ _ hs))
      (transport _ _ hm) (transport _ _ hb) (transport _ _ hr) _ _ _ _ _ _ pulled

/-- The cocycle law written with pull-backs passes along maps `k`, `k3`. -/
theorem dmModulePullback_cocyclePull_transport {T T' D D' X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hD' : IsDeligneMumford D')
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (k : StackInGroupoids.Hom D' D) (k3 : StackInGroupoids.Hom T' T)
    (m b r : StackInGroupoids.Hom T D) (m' b' r' : StackInGroupoids.Hom T' D')
    (a q : StackInGroupoids.Hom D X) (a' q' : StackInGroupoids.Hom D' X)
    (hs : a' = k ≫ₛ a) (hpr : q' = k ≫ₛ q) (hm : m' ≫ₛ k = k3 ≫ₛ m)
    (hb : b' ≫ₛ k = k3 ≫ₛ b) (hr : r' ≫ₛ k = k3 ≫ₛ r)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    (d₁ : m' ≫ₛ q' = r' ≫ₛ q') (d₂ : m' ≫ₛ a' = b' ≫ₛ a') (d₃ : b' ≫ₛ q' = r' ≫ₛ a')
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (lin' : (dmModulePullback q' hX hD').obj M ≅ (dmModulePullback a' hX hD').obj M)
    (hlin : HEq lin'.inv (dmModulePullbackHom k hD' hD hX lin.inv))
    (law : dmModulePullbackHom m hT hD hX lin.inv ≫ eqToHom (congrArg (fun s => (dmModulePullback s hX hT).obj M) c₁) =
        (eqToHom (congrArg (fun s => (dmModulePullback s hX hT).obj M) c₂) ≫ dmModulePullbackHom b hT hD hX lin.inv) ≫
          eqToHom (congrArg (fun s => (dmModulePullback s hX hT).obj M) c₃) ≫ dmModulePullbackHom r hT hD hX lin.inv) :
    dmModulePullbackHom m' hT' hD' hX lin'.inv ≫ eqToHom (congrArg (fun s => (dmModulePullback s hX hT').obj M) d₁) =
        (eqToHom (congrArg (fun s => (dmModulePullback s hX hT').obj M) d₂) ≫ dmModulePullbackHom b' hT' hD' hX lin'.inv) ≫
          eqToHom (congrArg (fun s => (dmModulePullback s hX hT').obj M) d₃) ≫ dmModulePullbackHom r' hT' hD' hX lin'.inv := by
  exact cocyclePull_of_pulledBack hX hD hD' hT hT' k k3 m b r m' b' r' a q a' q'
    hs hpr hm hb hr c₁ c₂ c₃ d₁ d₂ d₃ lin lin' hlin
    (cocyclePull_pulledBack hX hD hT hT' k3 m b r a q c₁ c₂ c₃ lin law)

/-- The body of the cocycle law, at arbitrary maps, passes along maps `k`, `k3`. -/
theorem dmModulePullback_cocycleBody_transport {T T' D D' X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hD : IsDeligneMumford D) (hD' : IsDeligneMumford D')
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (k : StackInGroupoids.Hom D' D) (k3 : StackInGroupoids.Hom T' T)
    (m b r : StackInGroupoids.Hom T D) (m' b' r' : StackInGroupoids.Hom T' D')
    (a q : StackInGroupoids.Hom D X) (a' q' : StackInGroupoids.Hom D' X)
    (hs : a' = k ≫ₛ a) (hpr : q' = k ≫ₛ q) (hm : m' ≫ₛ k = k3 ≫ₛ m)
    (hb : b' ≫ₛ k = k3 ≫ₛ b) (hr : r' ≫ₛ k = k3 ≫ₛ r)
    (c₁ : m ≫ₛ q = r ≫ₛ q) (c₂ : m ≫ₛ a = b ≫ₛ a) (c₃ : b ≫ₛ q = r ≫ₛ a)
    (d₁ : m' ≫ₛ q' = r' ≫ₛ q') (d₂ : m' ≫ₛ a' = b' ≫ₛ a') (d₃ : b' ≫ₛ q' = r' ≫ₛ a')
    {M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (lin : (dmModulePullback q hX hD).obj M ≅ (dmModulePullback a hX hD).obj M)
    (lin' : (dmModulePullback q' hX hD').obj M ≅ (dmModulePullback a' hX hD').obj M)
    (hlin : HEq lin'.inv (dmModulePullbackHom k hD' hD hX lin.inv))
    (law : (dmModulePullbackComp m a hT hD hX).inv.app M ≫
          (dmModulePullback m hD hT).map lin.inv ≫
          (dmModulePullbackComp m q hT hD hX).hom.app M ≫
          (dmModulePullbackCongr hX hT c₁).hom.app M =
        ((dmModulePullbackCongr hX hT c₂).hom.app M ≫
            (dmModulePullbackComp b a hT hD hX).inv.app M ≫
            (dmModulePullback b hD hT).map lin.inv ≫
            (dmModulePullbackComp b q hT hD hX).hom.app M) ≫
          (dmModulePullbackCongr hX hT c₃).hom.app M ≫
          (dmModulePullbackComp r a hT hD hX).inv.app M ≫
          (dmModulePullback r hD hT).map lin.inv ≫
          (dmModulePullbackComp r q hT hD hX).hom.app M) :
    (dmModulePullbackComp m' a' hT' hD' hX).inv.app M ≫
        (dmModulePullback m' hD' hT').map lin'.inv ≫
        (dmModulePullbackComp m' q' hT' hD' hX).hom.app M ≫
        (dmModulePullbackCongr hX hT' d₁).hom.app M =
      ((dmModulePullbackCongr hX hT' d₂).hom.app M ≫
          (dmModulePullbackComp b' a' hT' hD' hX).inv.app M ≫
          (dmModulePullback b' hD' hT').map lin'.inv ≫
          (dmModulePullbackComp b' q' hT' hD' hX).hom.app M) ≫
        (dmModulePullbackCongr hX hT' d₃).hom.app M ≫
        (dmModulePullbackComp r' a' hT' hD' hX).inv.app M ≫
        (dmModulePullback r' hD' hT').map lin'.inv ≫
        (dmModulePullbackComp r' q' hT' hD' hX).hom.app M := by
  have g₀ : dmModulePullbackHom m hT hD hX lin.inv ≫ (dmModulePullbackCongr hX hT c₁).hom.app M =
        ((dmModulePullbackCongr hX hT c₂).hom.app M ≫ dmModulePullbackHom b hT hD hX lin.inv) ≫
          (dmModulePullbackCongr hX hT c₃).hom.app M ≫ dmModulePullbackHom r hT hD hX lin.inv :=
    (pullbackHom_comp_right m hT hD hX lin.inv _).symm.trans (law.trans
      (congrArg₂ (fun x y => x ≫ (dmModulePullbackCongr hX hT c₃).hom.app M ≫ y)
        (pullbackHom_comp_left b hT hD hX lin.inv _)
        (dmModulePullbackHom_def r hT hD hX lin.inv).symm))
  have h₀ : dmModulePullbackHom m hT hD hX lin.inv ≫ eqToHom (congrArg (fun s => (dmModulePullback s hX hT).obj M) c₁) =
        (eqToHom (congrArg (fun s => (dmModulePullback s hX hT).obj M) c₂) ≫ dmModulePullbackHom b hT hD hX lin.inv) ≫
          eqToHom (congrArg (fun s => (dmModulePullback s hX hT).obj M) c₃) ≫ dmModulePullbackHom r hT hD hX lin.inv := by
    simpa only [dmModulePullbackCongr_hom_app] using g₀
  have h₁ := dmModulePullback_cocyclePull_transport hX hD hD' hT hT' k k3 m b r m' b' r' a q a' q'
    hs hpr hm hb hr c₁ c₂ c₃ d₁ d₂ d₃ lin lin' hlin h₀
  have g₁ : dmModulePullbackHom m' hT' hD' hX lin'.inv ≫
        (dmModulePullbackCongr hX hT' d₁).hom.app M =
      ((dmModulePullbackCongr hX hT' d₂).hom.app M ≫
          dmModulePullbackHom b' hT' hD' hX lin'.inv) ≫
        (dmModulePullbackCongr hX hT' d₃).hom.app M ≫
        dmModulePullbackHom r' hT' hD' hX lin'.inv := by
    simpa only [dmModulePullbackCongr_hom_app] using h₁
  exact (pullbackHom_comp_right m' hT' hD' hX lin'.inv _).trans (g₁.trans
    (congrArg₂ (fun x y => x ≫ (dmModulePullbackCongr hX hT' d₃).hom.app M ≫ y)
      (pullbackHom_comp_left b' hT' hD' hX lin'.inv _)
      (dmModulePullbackHom_def r' hT' hD' hX lin'.inv).symm).symm)

end HodgeAtoms
