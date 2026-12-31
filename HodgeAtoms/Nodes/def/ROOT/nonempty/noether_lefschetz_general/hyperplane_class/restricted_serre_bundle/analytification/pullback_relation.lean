module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Pulling back a linear relation between two local sections
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

universe u

/-- Let `a : B → A` be continuous, `φ : S → a_* R` a morphism of sheaves of rings and `M` a sheaf
of `S`-modules. If `s₁ ∈ M(U₁)`, `s₂ ∈ M(U₂)` and `c ∈ S(U₂)` satisfy `s₁ = c s₂` on `U₁ ∩ U₂`,
then their images in `φ^* M` satisfy `η s₁ = φ(c) η s₂` on `a⁻¹ U₁ ∩ a⁻¹ U₂`. -/
@[blueprint "pullback_unit_relation"]
theorem pullback_unit_relation
    {A B : TopCat.{u}} (a : B ⟶ A)
    [(Opens.map a).IsContinuous (Opens.grothendieckTopology A) (Opens.grothendieckTopology B)]
    {S : Sheaf (Opens.grothendieckTopology A) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology B) RingCat.{u}}
    (φ : S ⟶ ((Opens.map a).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology A) (Opens.grothendieckTopology B)).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]
    (M : SheafOfModules.{u} S) {U₁ U₂ : Opens A}
    (s₁ : M.val.obj (op U₁)) (s₂ : M.val.obj (op U₂)) (c : S.obj.obj (op U₂))
    (h : M.val.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁ =
      S.obj.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op c •
        M.val.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂) :
    ((SheafOfModules.pullback.{u} φ).obj M).val.map
        (homOfLE (inf_le_left : (Opens.map a).obj U₁ ⊓ (Opens.map a).obj U₂ ≤
          (Opens.map a).obj U₁)).op
        (show ((SheafOfModules.pullback.{u} φ).obj M).val.obj (op ((Opens.map a).obj U₁)) from
          ((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).unit.app M).val.app (op U₁) s₁) =
      R.obj.map (homOfLE (inf_le_right : (Opens.map a).obj U₁ ⊓ (Opens.map a).obj U₂ ≤
          (Opens.map a).obj U₂)).op (φ.hom.app (op U₂) c) •
        ((SheafOfModules.pullback.{u} φ).obj M).val.map
          (homOfLE (inf_le_right : (Opens.map a).obj U₁ ⊓ (Opens.map a).obj U₂ ≤
            (Opens.map a).obj U₂)).op
          (show ((SheafOfModules.pullback.{u} φ).obj M).val.obj (op ((Opens.map a).obj U₂)) from
            ((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).unit.app M).val.app
              (op U₂) s₂) := by
  let L := (SheafOfModules.pullback.{u} φ).obj M
  let η := (SheafOfModules.pullbackPushforwardAdjunction.{u} φ).unit.app M
  let ηa (P : Opens A) (x : M.val.obj (op P)) : L.val.obj (op ((Opens.map a).obj P)) :=
    η.val.app (op P) x
  have hLres {P Q T : (Opens B)ᵒᵖ} (f : P ⟶ Q) (g : Q ⟶ T) (k : P ⟶ T) (x : L.val.obj P) :
      L.val.map g (L.val.map f x) = L.val.map k x := by
    rw [← L.val.map_comp_apply]
    exact L.val.congr_map_apply (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) x
  have hη {P Q : Opens A} (k : Q ≤ P) (x : M.val.obj (op P)) :
      ηa Q (M.val.map (homOfLE k).op x) =
        L.val.map (homOfLE ((Opens.map a).monotone k)).op (ηa P x) :=
    PresheafOfModules.naturality_apply η.val (homOfLE k).op x
  let φr (Q : Opens A) : S.obj.obj (op Q) →+* R.obj.obj (op ((Opens.map a).obj Q)) :=
    (φ.hom.app (op Q)).hom
  let ρ {P Q : Opens B} (k : Q ≤ P) : R.obj.obj (op P) →+* R.obj.obj (op Q) :=
    (R.obj.map (homOfLE k).op).hom
  have hηsmul (Q : Opens A) (r : S.obj.obj (op Q)) (x : M.val.obj (op Q)) :
      ηa Q (r • x) = φr Q r • ηa Q x :=
    (η.val.app (op Q)).hom.map_smul r x
  have hφnat {P Q : Opens A} (k : Q ≤ P) (x : S.obj.obj (op P)) :
      φr Q (S.obj.map (homOfLE k).op x) = ρ ((Opens.map a).monotone k) (φr P x) :=
    congr($(φ.hom.naturality (homOfLE k).op) x)
  let I := (Opens.map a).obj U₁ ⊓ (Opens.map a).obj U₂
  let J := (Opens.map a).obj (U₁ ⊓ U₂)
  have hIJ : I ≤ J := fun _ hx => hx
  have hJ : ηa (U₁ ⊓ U₂) (M.val.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁) =
      φr (U₁ ⊓ U₂) (S.obj.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op c) •
        ηa (U₁ ⊓ U₂) (M.val.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂) :=
    (congrArg (ηa (U₁ ⊓ U₂)) h).trans (hηsmul _ _ _)
  rw [hη, hη, hφnat] at hJ
  have hI := congrArg (fun y => L.val.map (homOfLE hIJ).op y) hJ
  refine (hLres (homOfLE ((Opens.map a).monotone (inf_le_left : U₁ ⊓ U₂ ≤ U₁))).op
    (homOfLE hIJ).op (homOfLE inf_le_left).op (ηa U₁ s₁)).symm.trans (hI.trans ?_)
  refine (L.val.map_smul (homOfLE hIJ).op _ _).trans ?_
  have hr : R.obj.map (homOfLE hIJ).op (ρ ((Opens.map a).monotone
      (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) (φr U₂ c)) =
      R.obj.map (homOfLE (inf_le_right : I ≤ (Opens.map a).obj U₂)).op (φr U₂ c) := by
    change ((R.obj.map (homOfLE ((Opens.map a).monotone
      (inf_le_right : U₁ ⊓ U₂ ≤ U₂))).op) ≫ (R.obj.map (homOfLE hIJ).op)) (φr U₂ c) = _
    rw [← R.obj.map_comp]
    rfl
  have hy := hLres (homOfLE ((Opens.map a).monotone (inf_le_right : U₁ ⊓ U₂ ≤ U₂))).op
    (homOfLE hIJ).op (homOfLE (inf_le_right : I ≤ (Opens.map a).obj U₂)).op (ηa U₂ s₂)
  exact congrArg₂ (fun (r : R.obj.obj (op I)) (y : L.val.obj (op I)) => r • y) hr hy

end HodgeAtoms
