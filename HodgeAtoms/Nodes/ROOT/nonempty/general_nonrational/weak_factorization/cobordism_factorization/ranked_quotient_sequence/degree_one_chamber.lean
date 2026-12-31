module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_independence_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.intertwined_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.weight_first_power

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

private theorem appLE_rankOneTorusCharacterOnOpen {R : Type} [CommRing R] {P Q : Scheme}
    (f : P ⟶ Q) (g : Q ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left)
    (U : Q.Opens) (V : P.Opens) (h : V ≤ f ⁻¹ᵁ U) (b : ℤ) :
    f.appLE U V h (rankOneTorusCharacterOnOpen g U b) =
      rankOneTorusCharacterOnOpen (f ≫ g) V b := by
  have h1 : rankOneTorusCharacterOnOpen g U b =
      Q.presheaf.map U.leTop.op (rankOneTorusCharacterOnOpen g ⊤ b) := by
    have := rankOneTorusCharacterOnOpen_comp (𝟙 Q) g U b
    rw [Category.id_comp] at this
    exact this
  rw [rankOneTorusCharacterOnOpen_comp, h1, ← ConcreteCategory.comp_apply,
    Scheme.Hom.map_appLE, Scheme.Hom.appLE]
  rfl

/-- A section of the source sheaf with a character for the group `G = 𝔾_m` gives, through an
equivariant quotient map onto the line bundle of a chamber, a section of the first tensor power of
the line bundle with the same character for the split torus. -/
@[blueprint "HodgeAtoms.chamber_weight_degreeOne"]
theorem chamber_weight_degreeOne {K : Type} [CommRing K] {X Y : Scheme.{0}}
    {x : X ⟶ Spec (.of K)} {y : Y ⟶ Spec (.of K)}
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk y)]
    [ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk y)]
    {p : Over.mk x ⟶ Over.mk y} (chamber : RelativeGitChamber x y p)
    (π : Over.mk x ⟶ Over.mk y) (E : Y.Modules)
    (linY : (pullback ((Over.forget (Spec (.of K))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
          (X := Over.mk y)))).obj E ⟶
      (pullback ((Over.forget (Spec (.of K))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk y)))).obj E)
    (lin : (pullback ((Over.forget (Spec (.of K))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
          (X := Over.mk x)))).obj chamber.lineBundle.obj ⟶
      (pullback ((Over.forget (Spec (.of K))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)))).obj
          chamber.lineBundle.obj)
    (s : (pullback π.left).obj E ⟶ chamber.lineBundle.obj) :
    let G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
    let H := (splitTorusOver (Spec (.of K)) (Fin 1)).X
    let F := Over.forget (Spec (.of K))
    let a := F.map (ModObj.smul (M := G) (X := Over.mk x))
    let q := F.map (snd G (Over.mk x))
    let a₂ := F.map (ModObj.smul (M := G) (X := Over.mk y))
    let q₂ := F.map (snd G (Over.mk y))
    let Gπ := F.map (G ◁ π)
    ∀ (hjA : a ≫ π.left = Gπ ≫ a₂) (hjQ : Gπ ≫ q₂ = q ≫ π.left)
      (_hs : (pullback a).map s ≫ lin =
        ((pullbackComp a π.left).hom.app E ≫ (pullbackCongr hjA).hom.app E ≫
          (pullbackComp Gπ a₂).inv.app E ≫ (pullback Gπ).map linY ≫
          (pullbackComp Gπ q₂).hom.app E ≫ (pullbackCongr hjQ).hom.app E ≫
          (pullbackComp q π.left).inv.app E) ≫ (pullback q).map s)
      (k : (H ⊗ Over.mk x).left ⟶ (G ⊗ Over.mk x).left)
      (_hkfst : k ≫ F.map (fst G (Over.mk x)) =
        F.map (fst H (Over.mk x)) ≫ (splitTorusOverSpecIso K (Fin 1)).hom.hom.hom.left)
      (_hkq : k ≫ q = F.map (snd H (Over.mk x)))
      (_hlin : ∀ (U : X.Opens) (c : Γ((G ⊗ Over.mk x).left, q ⁻¹ᵁ U))
        (z : Γ(chamber.lineBundle.obj, U))
        (hk : F.map (snd H (Over.mk x)) ⁻¹ᵁ U ≤ k ⁻¹ᵁ (q ⁻¹ᵁ U)),
        sectionCharacterEquation a q _ _ lin (𝟙 _) U c z →
          sectionCharacterEquation (F.map (ModObj.smul (M := H) (X := Over.mk x)))
            (F.map (snd H (Over.mk x))) _ _ chamber.linearization.pullbackIso.hom (𝟙 _) U
            (k.appLE (q ⁻¹ᵁ U) _ hk c) z)
      (W : Y.Opens) (b : ℤ) (v : Γ(E, W))
      (_hv : sectionCharacterEquation a₂ q₂ E _ linY (𝟙 _) W
        (rankOneTorusCharacterOnOpen (F.map (fst G (Over.mk y))) (q₂ ⁻¹ᵁ W) b) v),
      let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from (Spec (.of K)))).counit.app
        (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
      let u : Γ(TauCeti.tensorPow chamber.lineBundle.obj 1, π.left ⁻¹ᵁ W) :=
        tmulRight chamber.lineBundle.obj (L := TauCeti.tensorPow chamber.lineBundle.obj 0)
          (U := π.left ⁻¹ᵁ W) (1 : Γ(X, π.left ⁻¹ᵁ W))
          (s.app (π.left ⁻¹ᵁ W) (π.left.pullbackSections E W v))
      sectionCharacterEquation (F.map (ModObj.smul (M := H) (X := Over.mk x)))
        (F.map (snd H (Over.mk x))) _ _ (chamber.characterTwist 0 1).pullbackIso.hom (𝟙 _)
        (π.left ⁻¹ᵁ W)
        (rankOneTorusCharacterOnOpen (F.map (fst H (Over.mk x)) ≫ prZ)
          (F.map (snd H (Over.mk x)) ⁻¹ᵁ (π.left ⁻¹ᵁ W)) b) u := by
  intro G H F a q a₂ q₂ Gπ hjA hjQ hs k hkfst hkq hlin W b v hv prZ u
  have hle : q ⁻¹ᵁ (π.left ⁻¹ᵁ W) ≤ Gπ ⁻¹ᵁ (q₂ ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hjQ]
  have h1 := sectionCharacterEquation_intertwine a q a₂ q₂ π.left Gπ hjA hjQ E
    chamber.lineBundle.obj linY lin s hs W _ v hv hle
  have hk : F.map (snd H (Over.mk x)) ⁻¹ᵁ (π.left ⁻¹ᵁ W) ≤
      k ⁻¹ᵁ (q ⁻¹ᵁ (π.left ⁻¹ᵁ W)) := by
    rw [← Scheme.Hom.comp_preimage k, hkq]
  have h2 := hlin _ _ _ hk h1
  have hfst : Gπ ≫ F.map (fst G (Over.mk y)) = F.map (fst G (Over.mk x)) := by
    change F.map (G ◁ π) ≫ F.map (fst G (Over.mk y)) = _
    rw [← F.map_comp, whiskerLeft_fst]
  have hc : k.appLE (q ⁻¹ᵁ (π.left ⁻¹ᵁ W)) _ hk (Gπ.appLE (q₂ ⁻¹ᵁ W) _ hle
      (rankOneTorusCharacterOnOpen (F.map (fst G (Over.mk y))) (q₂ ⁻¹ᵁ W) b)) =
      rankOneTorusCharacterOnOpen (F.map (fst H (Over.mk x)) ≫ prZ)
        (F.map (snd H (Over.mk x)) ⁻¹ᵁ (π.left ⁻¹ᵁ W)) b := by
    rw [appLE_rankOneTorusCharacterOnOpen, appLE_rankOneTorusCharacterOnOpen, hfst, hkfst]
    exact rankOneTorusCharacterOnOpen_splitTorusOverSpecIso _ _ b
  rw [hc] at h2
  obtain ⟨hpre, h3⟩ := (sectionCharacterEquation_iff ..).1 h2
  rw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h3
  refine (sectionCharacterEquation_iff ..).2 ⟨hpre, ?_⟩
  rw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact RelativeGitChamber.weight_tensorPow_one chamber (π.left ⁻¹ᵁ W) _ _ hpre h3

end HodgeAtoms
