module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_cocycle
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».chow.torus_character_line.char_unit_hom

public section

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {s r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))

/-- An equivariant map of torsors transports character cocycles by precomposition. -/
theorem torsorCocycle_map_groupHom
    (ρ : Torus s ⟶ Torus r) (χ : ULift.{u} (Fin r) →₀ ℤ) (ψ : ULift.{u} (Fin s) →₀ ℤ)
    (h : ρ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := k) ψ)
    {W E W' E' : Over S} [ModObj (Torus s).X E] [ModObj (Torus r).X E']
    (p : E ⟶ W) [IsFppfGTorsor (G := (Torus s).X) p]
    (p' : E' ⟶ W') [IsFppfGTorsor (G := (Torus r).X) p']
    {X X' : Scheme.{u}} (b : W.left ≅ X) (b' : W'.left ≅ X')
    (m : E ⟶ E')
    (hm : ∀ {Z : Over S} (t : Z ⟶ (Torus s).X) (q : Z ⟶ E),
      (t • q) ≫ m = (t ≫ ρ.hom.hom) • (q ≫ m))
    {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ E.left)
    (hf : f₁ ≫ p.left ≫ b.hom = f₂ ≫ p.left ≫ b.hom)
    (hf' : (f₁ ≫ m.left) ≫ p'.left ≫ b'.hom = (f₂ ≫ m.left) ≫ p'.left ≫ b'.hom) :
    (torsorCocycle p b (splitTorusOverSpecIso k (ULift.{u} (Fin s))).symm ψ f₁ f₂ hf).val =
      (torsorCocycle p' b' (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ
        (f₁ ≫ m.left) (f₂ ≫ m.left) hf').val := by
  have he : f₂ ≫ p.left = f₁ ≫ p.left := by
    rw [← cancel_mono b.hom, Category.assoc, Category.assoc, hf]
  have e₂ : f₂ ≫ E.hom = f₁ ≫ E.hom := by
    rw [← Over.w p, ← Category.assoc, he, Category.assoc]
  let q₁ : Over.mk (f₁ ≫ E.hom) ⟶ E := Over.homMk f₁ rfl
  let q₂ : Over.mk (f₁ ≫ E.hom) ⟶ E := Over.homMk f₂ e₂
  have hq : q₂ ≫ p = q₁ ≫ p := Over.OverMorphism.ext he
  have w₁ : (f₁ ≫ m.left) ≫ E'.hom = f₁ ≫ E.hom := by rw [Category.assoc, Over.w m]
  have w₂ : (f₂ ≫ m.left) ≫ E'.hom = f₁ ≫ E.hom := by rw [Category.assoc, Over.w m, e₂]
  have hq' : (q₂ ≫ m) ≫ p' = (q₁ ≫ m) ≫ p' := by
    apply Over.OverMorphism.ext
    change (f₂ ≫ m.left) ≫ p'.left = (f₁ ≫ m.left) ≫ p'.left
    exact (cancel_mono b'.hom).mp (((Category.assoc _ _ _).trans hf'.symm).trans
      (Category.assoc _ _ _).symm)
  let d := torsorDiff (G := (Torus s).X) p q₁ q₂ hq
  have hd := eq_torsorDiff (G := (Torus r).X) p' (q₁ ≫ m) (q₂ ≫ m) hq'
    (d ≫ ρ.hom.hom) ((hm d q₁).symm.trans
      (congrArg (· ≫ m) (torsorDiff_smul (G := (Torus s).X) p q₁ q₂ hq)))
  refine (torsorCocycle_val p b _ ψ f₁ f₂ hf rfl e₂ hq).trans ?_
  refine Eq.trans ?_ (torsorCocycle_val p' b' _ χ _ _ hf' w₁ w₂ hq').symm
  exact (congrArg Units.val (charUnit_comp_groupHom ρ χ ψ h d).symm).trans
    (congrArg (fun t => (charUnit (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ t).val) hd)

end HodgeAtoms.Stack
