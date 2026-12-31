module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.lowered
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

private theorem vcomp_assoc {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
    (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D) :
    (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
  Category.assoc (obj := StackInGroupoids.{u}) a b c

variable {X C D E : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hC : IsDeligneMumford C)
  (hD : IsDeligneMumford D) (hE : IsDeligneMumford E)
  {σ : StackInGroupoids.Hom X C} {g : StackInGroupoids.Hom D E}

/-- Two factorizations of one map give the same pull-back of a morphism, up to the
identifications of the ends. -/
private theorem dmModulePullbackHom_square {T T' : StackInGroupoids.{u}}
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    {k : StackInGroupoids.Hom T D} {j : StackInGroupoids.Hom T T'}
    {k' : StackInGroupoids.Hom T' E} (e : k ≫ₛ g = j ≫ₛ k') {p q : StackInGroupoids.Hom E C}
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (θ : (dmModulePullback p hC hE).obj M ⟶ (dmModulePullback q hC hE).obj N) :
    HEq (dmModulePullbackHom k hT hD hC (dmModulePullbackHom g hD hE hC θ))
      (dmModulePullbackHom j hT hT' hC (dmModulePullbackHom k' hT' hE hC θ)) :=
  (dmModulePullbackHom_vcomp k g hT hD hE hC θ).symm.trans
    ((dmModulePullbackHom_heq e hT hE hC rfl rfl HEq.rfl).trans
      (dmModulePullbackHom_vcomp j k' hT hT' hE hC θ))

/-- Identities of equal objects are equal up to the identification of the objects. -/
private theorem heq_id_of_eq {𝒜 : Type*} [Category* 𝒜] {A B : 𝒜} (h : A = B) :
    HEq (𝟙 A) (𝟙 B) := by
  subst h
  rfl

/-- The pull-back of an identity along any map is an identity. -/
private theorem dmModulePullbackHom_one {T D : StackInGroupoids.{u}} (hT : IsDeligneMumford T)
    (hD : IsDeligneMumford D) (hC : IsDeligneMumford C) (k : StackInGroupoids.Hom T D)
    (i : StackInGroupoids.Hom D C)
    (Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))) :
    dmModulePullbackHom k hT hD hC (𝟙 ((dmModulePullback i hC hD).obj Ω)) =
      𝟙 ((dmModulePullback (k ≫ₛ i) hC hT).obj Ω) :=
  (congrArg (dmModulePullbackHom k hT hD hC) (eqToHom_refl _ rfl).symm).trans
    ((dmModulePullbackHom_eqToHom k hT hD hC rfl Ω).trans (eqToHom_refl _ rfl))

/-- The morphism induced by an identity is an identity. -/
private theorem dmModulePullbackLower_one (i : StackInGroupoids.Hom X X)
    (Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))) :
    dmModulePullbackLower hX hX hC σ rfl rfl (𝟙 ((dmModulePullback (i ≫ₛ σ) hC hX).obj Ω)) =
      𝟙 ((dmModulePullback i hX hX).obj ((dmModulePullback σ hC hX).obj Ω)) :=
  (congrArg (dmModulePullbackLower hX hX hC σ rfl rfl) (eqToHom_refl _ rfl).symm).trans
    ((dmModulePullbackLower_eqToHom hX hX hC σ rfl rfl rfl rfl Ω).trans (eqToHom_refl _ rfl))

/-- The unit condition for a morphism on `E` gives the unit condition for the morphism on `D`
which it induces on the module pulled back along `σ`. The maps `i` and `j` stand for the
identities of `X` and `C`. -/
theorem dmModulePullbackLower_unit {p a : StackInGroupoids.Hom E C}
    {p' a' : StackInGroupoids.Hom D X} (hp : g ≫ₛ p = p' ≫ₛ σ) (ha : g ≫ₛ a = a' ≫ₛ σ)
    {w : StackInGroupoids.Hom X D} {w' : StackInGroupoids.Hom C E} (hw : w ≫ₛ g = σ ≫ₛ w')
    {i : StackInGroupoids.Hom X X} {j : StackInGroupoids.Hom C C} (hid : σ ≫ₛ j = i ≫ₛ σ)
    (hwp : w ≫ₛ p' = i) (hwa : w ≫ₛ a' = i) (hwp' : w' ≫ₛ p = j) (hwa' : w' ≫ₛ a = j)
    {Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (θ : (dmModulePullback p hC hE).obj Ω ⟶ (dmModulePullback a hC hE).obj Ω)
    (h : HEq (dmModulePullbackHom w' hC hE hC θ) (𝟙 ((dmModulePullback j hC hC).obj Ω))) :
    HEq (dmModulePullbackHom w hX hD hX (dmModulePullbackLower hD hX hC σ hp ha
        (dmModulePullbackHom g hD hE hC θ)))
      (𝟙 ((dmModulePullback i hX hX).obj ((dmModulePullback σ hC hX).obj Ω))) := by
  have h1 : HEq (dmModulePullbackHom w hX hD hC (dmModulePullbackHom g hD hE hC θ))
      (𝟙 ((dmModulePullback (i ≫ₛ σ) hC hX).obj Ω)) :=
    (dmModulePullbackHom_square hC hD hE hX hC hw θ).trans
      ((dmModulePullbackHom_heq rfl hX hC hC hwp' hwa' h).trans
        ((heq_of_eq (dmModulePullbackHom_one hX hC hC σ j Ω)).trans
          (heq_id_of_eq (congrArg (fun k => (dmModulePullback k hC hX).obj Ω) hid))))
  exact (heq_of_eq (dmModulePullbackHom_lower hD hX hC σ hX w hp ha
      ((congrArg (w ≫ₛ ·) hp).trans (vcomp_assoc _ _ _).symm)
      ((congrArg (w ≫ₛ ·) ha).trans (vcomp_assoc _ _ _).symm) _)).trans
    ((dmModulePullbackLower_heq hX hX hC σ _ _ rfl rfl hwp hwa h1).trans
      (heq_of_eq (dmModulePullbackLower_one hX hC i Ω)))

/-- The identities of the source and the target commute with every map. -/
theorem vcomp_id_eq_id_vcomp (σ : StackInGroupoids.Hom X C) :
    σ ≫ₛ Pseudofunctor.StrongTrans.id C.toSchPseudofunctor =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor ≫ₛ σ :=
  (Category.comp_id (obj := StackInGroupoids.{u}) σ).trans
    (Category.id_comp (obj := StackInGroupoids.{u}) σ).symm

/-- Composites of three morphisms agree when their outer factors do. -/
private theorem comp_eqToHom_comp_congr {𝒜 : Type*} [Category* 𝒜] {A B E F : 𝒜} (e : B = E)
    {φ φ' : A ⟶ B} {ψ ψ' : E ⟶ F} (h : φ = φ') (h' : ψ = ψ') :
    φ ≫ eqToHom e ≫ ψ = φ' ≫ eqToHom e ≫ ψ' := by
  subst h h'
  rfl

/-- The pull-back of a composite of three morphisms, the middle one an identification. -/
private theorem dmModulePullbackHom_three {T D : StackInGroupoids.{u}} (hT : IsDeligneMumford T)
    (hD : IsDeligneMumford D) (hC : IsDeligneMumford C) (k : StackInGroupoids.Hom T D)
    {p q q' r : StackInGroupoids.Hom D C} (c : q = q') (c' : k ≫ₛ q = k ≫ₛ q')
    {Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (φ : (dmModulePullback p hC hD).obj Ω ⟶ (dmModulePullback q hC hD).obj Ω)
    (ψ : (dmModulePullback q' hC hD).obj Ω ⟶ (dmModulePullback r hC hD).obj Ω) :
    dmModulePullbackHom k hT hD hC
        (φ ≫ eqToHom (congrArg (fun l => (dmModulePullback l hC hD).obj Ω) c) ≫ ψ) =
      dmModulePullbackHom k hT hD hC φ ≫
        eqToHom (congrArg (fun l => (dmModulePullback l hC hT).obj Ω) c') ≫
          dmModulePullbackHom k hT hD hC ψ := by
  subst c
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, dmModulePullbackHom_comp]

/-- The induced morphisms of three morphisms in a cocycle relation are in a cocycle relation. -/
private theorem dmModulePullbackLower_three {T : StackInGroupoids.{u}} (hT : IsDeligneMumford T)
    {f₁ f₁' f₂ f₂' f₃ f₃' : StackInGroupoids.Hom T X}
    {u₁ u₁' u₂ u₂' u₃ u₃' : StackInGroupoids.Hom T C}
    (h₁ : u₁ = f₁ ≫ₛ σ) (h₁' : u₁' = f₁' ≫ₛ σ) (h₂ : u₂ = f₂ ≫ₛ σ) (h₂' : u₂' = f₂' ≫ₛ σ)
    (h₃ : u₃ = f₃ ≫ₛ σ) (h₃' : u₃' = f₃' ≫ₛ σ) (e : f₁ = f₂) (e' : f₁' = f₃') (c : f₂' = f₃)
    (cu : u₂' = u₃)
    {Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    {φ₁ : (dmModulePullback u₁ hC hT).obj Ω ⟶ (dmModulePullback u₁' hC hT).obj Ω}
    {φ₂ : (dmModulePullback u₂ hC hT).obj Ω ⟶ (dmModulePullback u₂' hC hT).obj Ω}
    {φ₃ : (dmModulePullback u₃ hC hT).obj Ω ⟶ (dmModulePullback u₃' hC hT).obj Ω}
    (h : HEq φ₁ (φ₂ ≫ eqToHom (congrArg (fun l => (dmModulePullback l hC hT).obj Ω) cu) ≫ φ₃)) :
    HEq (dmModulePullbackLower hT hX hC σ h₁ h₁' φ₁)
      (dmModulePullbackLower hT hX hC σ h₂ h₂' φ₂ ≫
        eqToHom (congrArg (fun l => (dmModulePullback l hX hT).obj
          ((dmModulePullback σ hC hX).obj Ω)) c) ≫
          dmModulePullbackLower hT hX hC σ h₃ h₃' φ₃) := by
  subst c cu
  rw [eqToHom_refl, Category.id_comp] at h
  rw [eqToHom_refl, Category.id_comp, ← dmModulePullbackLower_comp]
  exact dmModulePullbackLower_heq hT hX hC σ _ _ _ _ e e' h

/-- Composites of two morphisms, the middle ends being identified, agree when their factors do. -/
private theorem comp_heq_congr {𝒜 : Type*} [Category* 𝒜]
    {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : 𝒜} (e₁ : x₁ = y₁) (e₂ : x₂ = y₂)
    (e₃ : x₃ = y₃) (e₄ : x₄ = y₄) (c : x₂ = x₃) (c' : y₂ = y₃)
    {φ : x₁ ⟶ x₂} {φ' : y₁ ⟶ y₂} {ψ : x₃ ⟶ x₄} {ψ' : y₃ ⟶ y₄}
    (h : HEq φ φ') (h' : HEq ψ ψ') :
    HEq (φ ≫ eqToHom c ≫ ψ) (φ' ≫ eqToHom c' ≫ ψ') := by
  subst e₁ e₂ e₃ e₄
  cases eq_of_heq h
  cases eq_of_heq h'
  rfl

/-- Pulling a cocycle condition back along `k`. -/
private theorem dmModulePullbackHom_pull_cocycle {T T' : StackInGroupoids.{u}}
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T') (k : StackInGroupoids.Hom T T')
    {x₁ x₂ y₁ y₂ y₃ y₄ : StackInGroupoids.Hom T' C} (e₁ : x₁ = y₁) (e₂ : x₂ = y₄) (c : y₂ = y₃)
    (c' : k ≫ₛ y₂ = k ≫ₛ y₃)
    {Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    {φ : (dmModulePullback x₁ hC hT').obj Ω ⟶ (dmModulePullback x₂ hC hT').obj Ω}
    {φ₂ : (dmModulePullback y₁ hC hT').obj Ω ⟶ (dmModulePullback y₂ hC hT').obj Ω}
    {φ₃ : (dmModulePullback y₃ hC hT').obj Ω ⟶ (dmModulePullback y₄ hC hT').obj Ω}
    (h : HEq φ (φ₂ ≫ eqToHom (congrArg (fun l => (dmModulePullback l hC hT').obj Ω) c) ≫ φ₃)) :
    HEq (dmModulePullbackHom k hT hT' hC φ)
      (dmModulePullbackHom k hT hT' hC φ₂ ≫
        eqToHom (congrArg (fun l => (dmModulePullback l hC hT).obj Ω) c') ≫
          dmModulePullbackHom k hT hT' hC φ₃) := by
  subst e₁ e₂
  cases eq_of_heq h
  exact heq_of_eq (dmModulePullbackHom_three hT hT' hC k c c' φ₂ φ₃)

/-- Equal composites with `g` have equal composites with `g ≫ x`. -/
private theorem face_comp {T T' : StackInGroupoids.{u}} {k : StackInGroupoids.Hom T T'}
    {j : StackInGroupoids.Hom T D} {j' : StackInGroupoids.Hom T' E} (hj : j ≫ₛ g = k ≫ₛ j')
    (x : StackInGroupoids.Hom E C) : j ≫ₛ (g ≫ₛ x) = k ≫ₛ (j' ≫ₛ x) :=
  (vcomp_assoc _ _ _).symm.trans ((congrArg (· ≫ₛ x) hj).trans (vcomp_assoc _ _ _))

/-- A cocycle condition on `E` for the maps `m'`, `b'`, `r'` gives one on `D` for the maps lying
over them. -/
private theorem dmModulePullbackHom_cocycle {p a : StackInGroupoids.Hom E C}
    {T T' : StackInGroupoids.{u}} (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (k : StackInGroupoids.Hom T T') {m b r : StackInGroupoids.Hom T D}
    {m' b' r' : StackInGroupoids.Hom T' E}
    (hm : m ≫ₛ g = k ≫ₛ m') (hb : b ≫ₛ g = k ≫ₛ b') (hr : r ≫ₛ g = k ≫ₛ r')
    (c₁' : m' ≫ₛ p = r' ≫ₛ p) (c₂' : m' ≫ₛ a = b' ≫ₛ a) (c₃' : b' ≫ₛ p = r' ≫ₛ a)
    (c₃g : b ≫ₛ (g ≫ₛ p) = r ≫ₛ (g ≫ₛ a))
    {Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (θ : (dmModulePullback a hC hE).obj Ω ⟶ (dmModulePullback p hC hE).obj Ω)
    (h : HEq (dmModulePullbackHom m' hT' hE hC θ)
      (dmModulePullbackHom b' hT' hE hC θ ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hC hT').obj Ω) c₃') ≫
          dmModulePullbackHom r' hT' hE hC θ)) :
    HEq (dmModulePullbackHom m hT hD hC (dmModulePullbackHom g hD hE hC θ))
      (dmModulePullbackHom b hT hD hC (dmModulePullbackHom g hD hE hC θ) ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hC hT).obj Ω) c₃g) ≫
          dmModulePullbackHom r hT hD hC (dmModulePullbackHom g hD hE hC θ)) := by
  exact (dmModulePullbackHom_square hC hD hE hT hT' hm θ).trans
    ((dmModulePullbackHom_pull_cocycle hC hT hT' k c₂' c₁' c₃' (congrArg (k ≫ₛ ·) c₃') h).trans
      (comp_heq_congr (congrArg (fun l => (dmModulePullback l hC hT).obj Ω) (face_comp hb a))
        (congrArg (fun l => (dmModulePullback l hC hT).obj Ω) (face_comp hb p))
        (congrArg (fun l => (dmModulePullback l hC hT).obj Ω) (face_comp hr a))
        (congrArg (fun l => (dmModulePullback l hC hT).obj Ω) (face_comp hr p))
        (congrArg (fun l => (dmModulePullback l hC hT).obj Ω) c₃g)
        (congrArg (fun l => (dmModulePullback l hC hT).obj Ω) (congrArg (k ≫ₛ ·) c₃'))
        (dmModulePullbackHom_square hC hD hE hT hT' hb θ)
        (dmModulePullbackHom_square hC hD hE hT hT' hr θ)).symm)

/-- The cocycle condition for a morphism on `E` gives the cocycle condition for the morphism on
`D` which it induces on the module pulled back along `σ`. -/
theorem dmModulePullbackLower_cocycle {p a : StackInGroupoids.Hom E C}
    {p' a' : StackInGroupoids.Hom D X} (hp : g ≫ₛ p = p' ≫ₛ σ) (ha : g ≫ₛ a = a' ≫ₛ σ)
    {T T' : StackInGroupoids.{u}} (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (k : StackInGroupoids.Hom T T') {m b r : StackInGroupoids.Hom T D}
    {m' b' r' : StackInGroupoids.Hom T' E}
    (hm : m ≫ₛ g = k ≫ₛ m') (hb : b ≫ₛ g = k ≫ₛ b') (hr : r ≫ₛ g = k ≫ₛ r')
    (c₁ : m ≫ₛ p' = r ≫ₛ p') (c₂ : m ≫ₛ a' = b ≫ₛ a') (c₃ : b ≫ₛ p' = r ≫ₛ a')
    (c₁' : m' ≫ₛ p = r' ≫ₛ p) (c₂' : m' ≫ₛ a = b' ≫ₛ a) (c₃' : b' ≫ₛ p = r' ≫ₛ a)
    {Ω : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing C.toSchPseudofunctor))}
    (θ : (dmModulePullback a hC hE).obj Ω ⟶ (dmModulePullback p hC hE).obj Ω)
    (h : HEq (dmModulePullbackHom m' hT' hE hC θ)
      (dmModulePullbackHom b' hT' hE hC θ ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hC hT').obj Ω) c₃') ≫
          dmModulePullbackHom r' hT' hE hC θ)) :
    HEq (dmModulePullbackHom m hT hD hX (dmModulePullbackLower hD hX hC σ ha hp
        (dmModulePullbackHom g hD hE hC θ)))
      (dmModulePullbackHom b hT hD hX (dmModulePullbackLower hD hX hC σ ha hp
          (dmModulePullbackHom g hD hE hC θ)) ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj
          ((dmModulePullback σ hC hX).obj Ω)) c₃) ≫
          dmModulePullbackHom r hT hD hX (dmModulePullbackLower hD hX hC σ ha hp
            (dmModulePullbackHom g hD hE hC θ))) := by
  have up : ∀ (j : StackInGroupoids.Hom T D) {x : StackInGroupoids.Hom E C}
      {x' : StackInGroupoids.Hom D X}, g ≫ₛ x = x' ≫ₛ σ →
      j ≫ₛ (g ≫ₛ x) = (j ≫ₛ x') ≫ₛ σ := fun j _ _ hx =>
    (congrArg (j ≫ₛ ·) hx).trans (vcomp_assoc _ _ _).symm
  have c₃g : b ≫ₛ (g ≫ₛ p) = r ≫ₛ (g ≫ₛ a) :=
    (up b hp).trans ((congrArg (· ≫ₛ σ) c₃).trans (up r ha).symm)
  have h1 := dmModulePullbackHom_cocycle hC hD hE hT hT' k hm hb hr c₁' c₂' c₃' c₃g θ h
  exact (heq_of_eq (dmModulePullbackHom_lower hD hX hC σ hT m ha hp (up m ha) (up m hp) _)).trans
    ((dmModulePullbackLower_three hX hC hT (up m ha) (up m hp) (up b ha) (up b hp) (up r ha)
      (up r hp) c₂ c₁ c₃ c₃g h1).trans
        (heq_of_eq (comp_eqToHom_comp_congr _
          (dmModulePullbackHom_lower hD hX hC σ hT b ha hp (up b ha) (up b hp) _).symm
          (dmModulePullbackHom_lower hD hX hC σ hT r ha hp (up r ha) (up r hp) _).symm)))

end HodgeAtoms
