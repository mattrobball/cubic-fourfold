module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_linearization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_scalar_mul

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open scoped MonObj CategoryTheory.Obj

namespace HodgeAtoms

/-- A linearization multiplied by an invertible function on the product with the group is again
a linearization, if the function is `1` along the unit and multiplicative along the group law. -/
private theorem scalarTwist_exists
    {S : Scheme} {G : Over S} [GrpObj G] {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : CoherentLinearizationGeneral (G := G) p E)
    (c : Γ((Over.forget S).obj (G ⊗ Over.mk p), ⊤)ˣ)
    (hu : ((Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p)))).appTop c.val = 1)
    (hm : ((Over.forget S).map (μ[G] ▷ (Over.mk p))).appTop c.val =
      ((Over.forget S).map
          ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))).appTop c.val *
        ((Over.forget S).map ((α_ G G (Over.mk p)).hom ≫
          (G ◁ ModObj.smul (M := G) (X := Over.mk p)))).appTop c.val) :
    ∃ L' : CoherentLinearizationGeneral (G := G) p E,
      L'.pullbackIso.hom = L.pullbackIso.hom ≫
        globalSectionsSmul
          ((pullback ((Over.forget S).map (snd G (Over.mk p)))).obj E) c.val :=
  by
  obtain ⟨a, ha⟩ : ∃ a, a = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (Over.forget S).map (snd G (Over.mk p)) := ⟨_, rfl⟩
  obtain ⟨u, hud⟩ : ∃ u, u = (Over.forget S).map
    ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = (Over.forget S).map (μ[G] ▷ (Over.mk p)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (Over.forget S).map
    ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (Over.forget S).map
    ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))) := ⟨_, rfl⟩
  have h1 : (η[G] ▷ Over.mk p) ≫ ModObj.smul (M := G) (X := Over.mk p) =
      (λ_ (Over.mk p)).hom := ModObj.one_smul_self (M := G) (Over.mk p)
  have h2 : (μ[G] ▷ Over.mk p) ≫ ModObj.smul (M := G) (X := Over.mk p) =
      (α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)) ≫
        ModObj.smul (M := G) (X := Over.mk p) := ModObj.mul_smul_self (M := G) (Over.mk p)
  have hua : u ≫ a = 𝟙 X := by
    rw [hud, ha, ← Functor.map_comp, Category.assoc, h1, Iso.inv_hom_id]
    exact (Over.forget S).map_id _
  have huq : u ≫ q = 𝟙 X := by
    rw [hud, hq, ← Functor.map_comp, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    exact (Over.forget S).map_id _
  have hma : m ≫ a = b ≫ a := by
    rw [hmd, hb, ha, ← Functor.map_comp, ← Functor.map_comp, h2, Category.assoc]
  have hbq : b ≫ q = r ≫ a := by
    rw [hb, hq, hr, ha, ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
      Category.assoc, whiskerLeft_snd]
  have hmq : m ≫ q = r ≫ q := by
    rw [hmd, hq, hr, ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
      whiskerRight_snd, associator_hom_snd_snd]
  obtain ⟨φ, hφ, hunit, hcoc⟩ := CoherentLinearizationGeneral.laws_of_eq p ha hq hud hmd hb hr
    hua huq hma hbq hmq L
  have hheq : HEq φ L.pullbackIso :=
    hφ (fun _ _ θ => HEq θ L.pullbackIso) HEq.rfl
  rw [← hud] at hu
  rw [← hmd, ← hb, ← hr] at hm
  obtain ⟨lin, hlin⟩ := CoherentLinearizationGeneral.exists_of_laws p ha hq hud hmd hb hr
    hua huq hma hbq hmq L.isCoherent
    (φ ≪≫ asIso (globalSectionsSmul ((pullback q).obj E) c.val))
    (scalarTwistUnitLaw hua huq E φ c hu hunit)
    (scalarTwistCocycleLaw hma hbq hmq E φ c hm hcoc)
  refine ⟨lin, ?_⟩
  obtain ⟨φ', hφ', haq, hqq, hlin'⟩ := hlin
    (fun a' q' θ => ∃ φ' : (pullback a').obj E ≅ (pullback q').obj E, HEq φ' φ ∧ a' = a ∧
      q' = q ∧ θ.hom = φ'.hom ≫ globalSectionsSmul ((pullback q').obj E) c.val)
    ⟨φ, HEq.rfl, rfl, rfl, rfl⟩
  obtain rfl := eq_of_heq (hφ'.trans hheq)
  exact hlin'

/-- Pulling back the character of weight `b` of a morphism to the integral split torus gives the
character of the composite. -/
private theorem appTop_rankOneTorusCharacterOnOpen {P Q : Scheme.{0}} (f : P ⟶ Q)
    (g : Q ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1))).left) (b : ℤ) :
    f.appTop (rankOneTorusCharacterOnOpen g ⊤ b) = rankOneTorusCharacterOnOpen (f ≫ g) ⊤ b := by
  rw [rankOneTorusCharacterOnOpen_comp f g ⊤ b]
  symm
  show P.presheaf.map (𝟙 (Opposite.op ⊤)) _ = _
  simp

/-- The character of weight `0` is `1`. -/
private theorem rankOneTorusCharacterOnOpen_zero {P : Scheme.{0}}
    (g : P ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1))).left) :
    rankOneTorusCharacterOnOpen g ⊤ 0 = 1 := by
  have hcast : ∀ {A B : Scheme.{0}} (h : A = B), (h ▸ (1 : Γ(A, ⊤)) : Γ(B, ⊤)) = 1 := by
    intro A B h; subst h; rfl
  have hone : (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (0 : ℤ)))
      (1 : ULift.{0} ℤ) : MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 1 →₀ ℤ))) = 1 := by
    rw [Finsupp.single_zero]; rfl
  dsimp only [rankOneTorusCharacterOnOpen]
  rw [hone, map_one, hcast, map_one, map_one]

/-- The projection from the split torus over `S` to the integral split torus. -/
private noncomputable abbrev splitTorusProj (S : Scheme.{0}) :
    (splitTorusOver S (Fin 1)).X.left ⟶
      (Grp.X (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1))).left :=
  ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app
    (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left

/-- The character of weight `b` on a product of two points of the split torus over `S` is the
product of its values on the two points. -/
private theorem splitTorusCharacter_mul {S : Scheme.{0}} {T : Over S}
    (g₁ g₂ : T ⟶ (splitTorusOver S (Fin 1)).X) (b : ℤ) :
    rankOneTorusCharacterOnOpen ((g₁ * g₂).left ≫ splitTorusProj S) ⊤ b =
      rankOneTorusCharacterOnOpen (g₁.left ≫ splitTorusProj S) ⊤ b *
        rankOneTorusCharacterOnOpen (g₂.left ≫ splitTorusProj S) ⊤ b := by
  let adj := Over.mapPullbackAdj (specULiftZIsTerminal.from S)
  let GZ := (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X
  let e₁ : (Over.map (specULiftZIsTerminal.from S)).obj T ⟶ GZ := (adj.homEquiv T GZ).symm g₁
  let e₂ : (Over.map (specULiftZIsTerminal.from S)).obj T ⟶ GZ := (adj.homEquiv T GZ).symm g₂
  have h3 : adj.homEquiv T GZ e₁ = g₁ := Equiv.apply_symm_apply _ _
  have h4 : adj.homEquiv T GZ e₂ = g₂ := Equiv.apply_symm_apply _ _
  have h : adj.homEquiv T GZ (e₁ * e₂) = adj.homEquiv T GZ e₁ * adj.homEquiv T GZ e₂ :=
    (congrArg (fun c => adj.unit.app T ≫ c)
      ((Over.pullback (specULiftZIsTerminal.from S)).map_mul e₁ e₂)).trans
      (MonObj.comp_mul _ _ _)
  have hmul : (adj.homEquiv T GZ).symm (g₁ * g₂) = e₁ * e₂ :=
    (Equiv.symm_apply_eq _).mpr (h.trans (congrArg₂ (· * ·) h3 h4)).symm
  have h₁ : e₁.left = g₁.left ≫ splitTorusProj S := by rfl
  have h₂ : e₂.left = g₂.left ≫ splitTorusProj S := by rfl
  have h₁₂ : (e₁ * e₂).left = (g₁ * g₂).left ≫ splitTorusProj S := by rw [← hmul]; rfl
  have key := normalizedAffineScalarMul (R := ULift.{0} ℤ)
    (TauCeti.SplitTorus.characterGroup (Fin 1)) e₁ e₂
    (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) (W := ⊤)
  rw [← h₁, ← h₂, ← h₁₂]
  exact key

/-- The character of weight `b` takes the value `1` at the unit point of the split torus. -/
private theorem splitTorusCharacter_one {S : Scheme.{0}} (T : Over S) (b : ℤ) :
    rankOneTorusCharacterOnOpen
      ((1 : T ⟶ (splitTorusOver S (Fin 1)).X).left ≫ splitTorusProj S) ⊤ b = 1 := by
  have hsq := splitTorusCharacter_mul (1 : T ⟶ (splitTorusOver S (Fin 1)).X) 1 b
  rw [mul_one] at hsq
  have hinv := rankOneTorusCharacterOnOpen_add
    ((1 : T ⟶ (splitTorusOver S (Fin 1)).X).left ≫ splitTorusProj S) ⊤ b (-b)
  rw [add_neg_cancel, rankOneTorusCharacterOnOpen_zero] at hinv
  calc _ = _ * (_ * _) := by rw [← hinv, mul_one]
    _ = _ * _ * _ := (mul_assoc _ _ _).symm
    _ = _ * _ := by rw [← hsq]
    _ = 1 := hinv.symm

/-- Pulling back the character of weight `b` along a morphism over `S` gives the character of the
composite point of the split torus. -/
private theorem splitTorusCharacter_pull {S : Scheme.{0}} {T W : Over S} (h : T ⟶ W)
    (π : W ⟶ (splitTorusOver S (Fin 1)).X) (g : T ⟶ (splitTorusOver S (Fin 1)).X)
    (hg : h ≫ π = g) (b : ℤ) :
    h.left.appTop (rankOneTorusCharacterOnOpen (π.left ≫ splitTorusProj S) ⊤ b) =
      rankOneTorusCharacterOnOpen (g.left ≫ splitTorusProj S) ⊤ b := by
  subst hg
  exact (appTop_rankOneTorusCharacterOnOpen _ _ _).trans
    (congrArg (fun f => rankOneTorusCharacterOnOpen f ⊤ b) (Category.assoc _ _ _).symm)

/-- A coherent linearization for the rank-one split torus, multiplied by the character of weight
`b` pulled back from the torus factor, is again a coherent linearization. -/
theorem characterTwistLinearization_exists
    {S X : Scheme.{0}} (x : X ⟶ S) [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    (E : X.Modules)
    (L : CoherentLinearizationGeneral (G := (splitTorusOver S (Fin 1)).X) x E) (b : ℤ) :
    let G := (splitTorusOver S (Fin 1)).X
    let q := (Over.forget S).map (snd G (Over.mk x))
    let π := (Over.forget S).map (fst G (Over.mk x))
    let prZ : G.left ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1))).left :=
      ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app
        (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
    ∃ L' : CoherentLinearizationGeneral (G := G) x E,
      L'.pullbackIso.hom = L.pullbackIso.hom ≫
        globalSectionsSmul ((pullback q).obj E)
          (rankOneTorusCharacterOnOpen (π ≫ prZ) ⊤ b) := by
  intro G q π prZ
  have h0 : ∀ e : ℤ, rankOneTorusCharacterOnOpen (π ≫ prZ) ⊤ e *
      rankOneTorusCharacterOnOpen (π ≫ prZ) ⊤ (-e) = 1 := by
    intro e
    rw [← rankOneTorusCharacterOnOpen_add, add_neg_cancel, rankOneTorusCharacterOnOpen_zero]
  let c : Γ((Over.forget S).obj (G ⊗ Over.mk x), ⊤)ˣ :=
    ⟨rankOneTorusCharacterOnOpen (π ≫ prZ) ⊤ b, rankOneTorusCharacterOnOpen (π ≫ prZ) ⊤ (-b),
      h0 b, by rw [mul_comm]; exact h0 b⟩
  refine scalarTwist_exists x E L c ?_ ?_
  · refine (splitTorusCharacter_pull ((λ_ (Over.mk x)).inv ≫ (η[G] ▷ (Over.mk x)))
      (fst G (Over.mk x)) 1 ?_ b).trans (splitTorusCharacter_one (Over.mk x) b)
    rw [Category.assoc, whiskerRight_fst, ← Category.assoc, MonObj.one_eq_one]
    simp only [MonObj.comp_one]
  · let g₁ : (G ⊗ G) ⊗ Over.mk x ⟶ G := fst (G ⊗ G) (Over.mk x) ≫ fst G G
    let g₂ : (G ⊗ G) ⊗ Over.mk x ⟶ G := fst (G ⊗ G) (Over.mk x) ≫ snd G G
    have h₁ : ((α_ G G (Over.mk x)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk x))) ≫
        fst G (Over.mk x) = g₁ := by
      rw [Category.assoc, whiskerLeft_fst, associator_hom_fst]
    have h₂ : ((α_ G G (Over.mk x)).hom ≫ snd G (G ⊗ (Over.mk x))) ≫ fst G (Over.mk x) = g₂ := by
      rw [Category.assoc, associator_hom_snd_fst]
    have h₁₂ : (μ[G] ▷ (Over.mk x)) ≫ fst G (Over.mk x) = g₁ * g₂ := by
      rw [whiskerRight_fst, Hom.mul_def]
      exact congrArg (· ≫ μ[G]) (lift_comp_fst_snd _).symm
    refine (splitTorusCharacter_pull _ _ _ h₁₂ b).trans ?_
    rw [splitTorusCharacter_mul, mul_comm]
    exact congrArg₂ (· * ·) (splitTorusCharacter_pull _ _ _ h₂ b).symm
      (splitTorusCharacter_pull _ _ _ h₁ b).symm

/-- The linearization of the `d`-th tensor power of a linearized sheaf, twisted by the character
of weight `-d r`, is a coherent linearization. -/
theorem characterTwist_exists
    {S X : Scheme.{0}} (x : X ⟶ S) [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    (E : X.Modules)
    (L : CoherentLinearizationGeneral (G := (splitTorusOver S (Fin 1)).X) x E)
    (r : ℤ) (d : ℕ) (hcoh : SheafOfModules.IsCoherent (TauCeti.tensorPow E d)) :
    let G := (splitTorusOver S (Fin 1)).X
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
    let q := (Over.forget S).map (snd G (Over.mk x))
    let π := (Over.forget S).map (fst G (Over.mk x))
    let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app
      (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
    ∃ L' : CoherentLinearizationGeneral (G := G) x (TauCeti.tensorPow E d),
      ∀ (U : (G ⊗ Over.mk x).left.Opens)
        (m : Γ((pullback a).obj (TauCeti.tensorPow E d), U)),
        (pullbackTensorPowComparison q E d).app U (L'.pullbackIso.hom.app U m) =
          rankOneTorusCharacterOnOpen (π ≫ prZ) U (-((d : ℤ) * r)) •
            (TauCeti.tensorPowMap L.pullbackIso.hom d).app U
              ((pullbackTensorPowComparison a E d).app U m) := by
  intro G a q π prZ
  obtain ⟨L₂, hL₂⟩ := tensorPowLinearization_exists x E L d hcoh
  obtain ⟨L₃, hL₃⟩ := characterTwistLinearization_exists x (TauCeti.tensorPow E d) L₂
    (-((d : ℤ) * r))
  refine ⟨L₃, fun U m => ?_⟩
  have hres : ∀ {P : Scheme.{0}}
      (g : P ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1))).left)
      (V : P.Opens) (e : ℤ),
      P.presheaf.map V.leTop.op (rankOneTorusCharacterOnOpen g ⊤ e) =
        rankOneTorusCharacterOnOpen g V e := by
    intro P g V e
    dsimp only [rankOneTorusCharacterOnOpen]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hiso : L₂.pullbackIso.hom ≫ pullbackTensorPowComparison q E d =
      pullbackTensorPowComparison a E d ≫ TauCeti.tensorPowMap L.pullbackIso.hom d := by
    rw [hL₂]
    exact tensorPowPullbackIso_hom_comparison a q E d L.pullbackIso
  rw [hL₃]
  change (pullbackTensorPowComparison q E d).app U ((globalSectionsSmul _
    (rankOneTorusCharacterOnOpen (π ≫ prZ) ⊤ (-((d : ℤ) * r)))).app U
      (L₂.pullbackIso.hom.app U m)) = _
  rw [globalSectionsSmul_app]
  change (pullbackTensorPowComparison q E d).app U
    ((show Γ((G ⊗ Over.mk x).left, U) from
      (G ⊗ Over.mk x).left.presheaf.map U.leTop.op
        (rankOneTorusCharacterOnOpen (π ≫ prZ) ⊤ (-((d : ℤ) * r)))) •
      L₂.pullbackIso.hom.app U m) = _
  rw [Scheme.Modules.Hom.app_smul, hres]
  exact congrArg _ (congrArg (fun k => k.app U m) hiso)

end HodgeAtoms
