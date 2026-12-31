module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_independence_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- The sections with a given character form an additive subgroup. -/
@[blueprint "HodgeAtoms.exists_addSubgroup_symmetricCoordinateWeight"]
theorem exists_addSubgroup_symmetricCoordinateWeight {S Y : Scheme} {G : Over S} [GrpObj G]
    (y : Y ⟶ S) [ModObj G (Over.mk y)] (D : QuasicoherentSheaf Y)
    (L : CoherentLinearizationGeneral (G := G) y D.obj)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk y)) =
      (Over.forget S).map (snd G (Over.mk y)))
    (W : Y.Opens) (d : ℕ) (χ : Γ(G.left, ⊤)) :
    ∃ N : AddSubgroup Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W),
      ∀ a, a ∈ N ↔ a ∈ symmetricCoordinateWeight y D L W d χ := by
  let P : Scheme := (G ⊗ Over.mk y).left
  let a : P ⟶ Y := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk y))
  let q : P ⟶ Y := (Over.forget S).map (snd G (Over.mk y))
  let c : Γ(P, q ⁻¹ᵁ W) := P.presheaf.map (q ⁻¹ᵁ W).leTop.op
    (((Over.forget S).map (fst G (Over.mk y))).appTop χ)
  let e := (eqToHom (gradedSymmetricAlgebra_obj_obj_X D d)).app W
  let f := (Scheme.Modules.pullbackSymmetricPowerComparison a d).app D.obj ≫
    (SheafOfModules.symmetricPower P.sheaf d).map L.pullbackIso.hom
  let g := (Scheme.Modules.pullbackSymmetricPowerComparison q d).app D.obj
  have hmem : ∀ s, s ∈ symmetricCoordinateWeight y D L W d χ ↔
      ∃ h : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W,
        f.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE _ W (q ⁻¹ᵁ W) h (e s)) =
          c • g.app (q ⁻¹ᵁ W) (q.pullbackSections _ W (e s)) := by
    intro s
    exact (mem_symmetricCoordinateWeight_iff ..).trans
      ((gradedSymmetricCharacterEquation_iff ..).trans
        ((symmetricPowerCharacterEquation_iff ..).trans (sectionCharacterEquation_iff ..)))
  have hle : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W := by
    change _ ≤ ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk y))) ⁻¹ᵁ W
    rw [haq]
  have hz : (0 : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W)) ∈
      symmetricCoordinateWeight y D L W d χ := by
    refine (hmem 0).2 ⟨hle, ?_⟩
    simp only [map_zero, smul_zero]
  have ha : ∀ s t, s ∈ symmetricCoordinateWeight y D L W d χ →
      t ∈ symmetricCoordinateWeight y D L W d χ →
      s + t ∈ symmetricCoordinateWeight y D L W d χ := by
    intro s t hs ht
    obtain ⟨_, h1⟩ := (hmem s).1 hs
    obtain ⟨_, h2⟩ := (hmem t).1 ht
    refine (hmem _).2 ⟨hle, ?_⟩
    simp only [map_add, smul_add]
    exact congrArg₂ (· + ·) h1 h2
  have hn : ∀ s, s ∈ symmetricCoordinateWeight y D L W d χ →
      -s ∈ symmetricCoordinateWeight y D L W d χ := by
    intro s hs
    obtain ⟨_, h1⟩ := (hmem s).1 hs
    refine (hmem _).2 ⟨hle, ?_⟩
    simp only [map_neg, smul_neg]
    exact congrArg Neg.neg h1
  exact ⟨{ carrier := symmetricCoordinateWeight y D L W d χ
           zero_mem' := hz
           add_mem' := fun hs ht => ha _ _ hs ht
           neg_mem' := fun hs => hn _ hs }, fun s => Iff.rfl⟩

/-- When the group acts trivially, the sections with a given character are stable under
multiplication by functions on the base. -/
@[blueprint "HodgeAtoms.smul_mem_symmetricCoordinateWeight"]
theorem smul_mem_symmetricCoordinateWeight {S Y : Scheme} {G : Over S} [GrpObj G]
    (y : Y ⟶ S) [ModObj G (Over.mk y)] (D : QuasicoherentSheaf Y)
    (L : CoherentLinearizationGeneral (G := G) y D.obj)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk y)) =
      (Over.forget S).map (snd G (Over.mk y)))
    (W : Y.Opens) (d : ℕ) (χ : Γ(G.left, ⊤)) (r : Γ(Y, W))
    (s : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W))
    (hs : s ∈ symmetricCoordinateWeight y D L W d χ) :
    r • s ∈ symmetricCoordinateWeight y D L W d χ := by
  let P : Scheme := (G ⊗ Over.mk y).left
  let a : P ⟶ Y := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk y))
  let q : P ⟶ Y := (Over.forget S).map (snd G (Over.mk y))
  let c : Γ(P, q ⁻¹ᵁ W) := P.presheaf.map (q ⁻¹ᵁ W).leTop.op
    (((Over.forget S).map (fst G (Over.mk y))).appTop χ)
  let M : Y.Modules := (SheafOfModules.symmetricPower Y.sheaf d).obj D.obj
  let e : Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W) → Γ(M, W) := fun t =>
    (eqToHom (gradedSymmetricAlgebra_obj_obj_X D d)).app W t
  let f := (Scheme.Modules.pullbackSymmetricPowerComparison a d).app D.obj ≫
    (SheafOfModules.symmetricPower P.sheaf d).map L.pullbackIso.hom
  let g := (Scheme.Modules.pullbackSymmetricPowerComparison q d).app D.obj
  have hmem : ∀ s, s ∈ symmetricCoordinateWeight y D L W d χ ↔
      ∃ h : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W,
        f.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE _ W (q ⁻¹ᵁ W) h (e s)) =
          c • g.app (q ⁻¹ᵁ W) (q.pullbackSections _ W (e s)) := by
    intro s
    exact (mem_symmetricCoordinateWeight_iff ..).trans
      ((gradedSymmetricCharacterEquation_iff ..).trans
        ((symmetricPowerCharacterEquation_iff ..).trans (sectionCharacterEquation_iff ..)))
  obtain ⟨hle, h⟩ := (hmem s).1 hs
  refine (hmem _).2 ⟨hle, ?_⟩
  have haq' : a = q := haq
  have hr : a.appLE W (q ⁻¹ᵁ W) hle r = q.appLE W (q ⁻¹ᵁ W) le_rfl r := by
    have key : ∀ (f g : P ⟶ Y) (hfg : f = g) (hf : q ⁻¹ᵁ W ≤ f ⁻¹ᵁ W)
        (hg : q ⁻¹ᵁ W ≤ g ⁻¹ᵁ W),
        f.appLE W (q ⁻¹ᵁ W) hf r = g.appLE W (q ⁻¹ᵁ W) hg r := by
      intro f g hfg hf hg
      subst hfg
      rfl
    exact key a q haq' hle le_rfl
  have he : e (r • s) = r • e s := Scheme.Modules.Hom.app_smul _ _ _
  change f.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE M W (q ⁻¹ᵁ W) hle (e (r • s))) =
    c • g.app (q ⁻¹ᵁ W) (q.pullbackSections M W (e (r • s)))
  change f.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE M W (q ⁻¹ᵁ W) hle (e s)) =
    c • g.app (q ⁻¹ᵁ W) (q.pullbackSections M W (e s)) at h
  have h1 : a.pullbackSectionsLE M W (q ⁻¹ᵁ W) hle (r • e s) =
      a.appLE W (q ⁻¹ᵁ W) hle r • a.pullbackSectionsLE M W (q ⁻¹ᵁ W) hle (e s) :=
    map_smulₛₗ _ _ _
  have h2 : q.pullbackSections M W (r • e s) =
      q.appLE W (q ⁻¹ᵁ W) le_rfl r • q.pullbackSections M W (e s) := by
    rw [← Scheme.Hom.pullbackSectionsLE_self q M W, ← Scheme.Hom.pullbackSectionsLE_self q M W]
    exact map_smulₛₗ _ _ _
  rw [he, h1, h2]
  refine (Scheme.Modules.Hom.app_smul _ _ _).trans ?_
  rw [Scheme.Modules.Hom.app_smul, h, hr]
  exact smul_comm _ _ _

/-- Sections of different characters are independent: a vanishing sum of them has every term
zero. -/
@[blueprint "HodgeAtoms.eq_zero_of_sum_mem_symmetricCoordinateWeight"]
theorem eq_zero_of_sum_mem_symmetricCoordinateWeight {K : Type} [Field K] [Infinite K]
    {Y : Scheme.{0}} (y : Y ⟶ Spec (.of K))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk y)]
    (D : QuasicoherentSheaf Y)
    (L : CoherentLinearizationGeneral
      (G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) y D.obj)
    (W : Y.Opens) (d : ℕ) (t : Finset ℤ)
    (σ : ℤ → Γ(((gradedSymmetricAlgebra Y).obj D).obj.X d, W))
    (hσ : ∀ w ∈ t, σ w ∈ symmetricCoordinateWeight y D L W d
      (rankOneTorusCharacterOnOpen
        (𝟙 (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))).left) ⊤ w))
    (h : ∑ w ∈ t, σ w = 0) : ∀ w ∈ t, σ w = 0 := by
  let G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
  let P : Scheme.{0} := (G ⊗ Over.mk y).left
  let a : P ⟶ Y := (Over.forget _).map (ModObj.smul (M := G) (X := Over.mk y))
  let q : P ⟶ Y := (Over.forget _).map (snd G (Over.mk y))
  let e := (eqToHom (gradedSymmetricAlgebra_obj_obj_X D d)).app W
  let f := (Scheme.Modules.pullbackSymmetricPowerComparison a d).app D.obj ≫
    (SheafOfModules.symmetricPower P.sheaf d).map L.pullbackIso.hom
  let g := (Scheme.Modules.pullbackSymmetricPowerComparison q d).app D.obj
  let c (w : ℤ) : Γ(P, q ⁻¹ᵁ W) := rankOneTorusCharacterOnOpen
    ((Over.forget _).map (fst G (Over.mk y))) (q ⁻¹ᵁ W) w
  have hc : ∀ w, P.presheaf.map (q ⁻¹ᵁ W).leTop.op
      (((Over.forget _).map (fst G (Over.mk y))).appTop
        (rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ w)) = c w := by
    intro w
    refine (rankOneTorusCharacterOnOpen_comp ((Over.forget _).map (fst G (Over.mk y))) (𝟙 G.left)
      (q ⁻¹ᵁ W) w).symm.trans ?_
    erw [Category.comp_id]
  have hmem : ∀ w ∈ t, ∃ h : q ⁻¹ᵁ W ≤ a ⁻¹ᵁ W,
      f.app (q ⁻¹ᵁ W) (a.pullbackSectionsLE _ W (q ⁻¹ᵁ W) h (e (σ w))) =
        c w • g.app (q ⁻¹ᵁ W) (q.pullbackSections _ W (e (σ w))) := by
    intro w hw
    have := (sectionCharacterEquation_iff ..).1
      ((symmetricPowerCharacterEquation_iff ..).1
        ((gradedSymmetricCharacterEquation_iff ..).1
          ((mem_symmetricCoordinateWeight_iff ..).1 (hσ w hw))))
    rw [hc] at this
    exact this
  have hsum : ∑ w ∈ t, c w • q.pullbackSections _ W (e (σ w)) = 0 := by
    rcases t.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · simp
    obtain ⟨hle, -⟩ := hmem w₀ hw₀
    have h0 : ∑ w ∈ t, f.app (q ⁻¹ᵁ W)
        (a.pullbackSectionsLE _ W (q ⁻¹ᵁ W) hle (e (σ w))) = 0 := by
      rw [← map_sum, ← map_sum, ← map_sum, h, map_zero, map_zero, map_zero]
    have h1 : g.app (q ⁻¹ᵁ W) (∑ w ∈ t, c w • q.pullbackSections _ W (e (σ w))) = 0 := by
      rw [map_sum, ← h0]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Scheme.Modules.Hom.app_smul]
      exact (hmem w hw).2.symm
    have hg : IsIso g := by
      change IsIso ((Scheme.Modules.pullbackSymmetricPowerComparison q d).app D.obj)
      infer_instance
    have h2 := congrArg ((inv g).app (q ⁻¹ᵁ W)) h1
    rwa [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, IsIso.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, map_zero] at h2
  have h3 := eq_zero_of_sum_rankOneCharacter_smul_pullbackSections_eq_zero y _ W t
    (fun w => e (σ w)) hsum
  intro w hw
  have h4 : e (σ w) = 0 := h3 w hw
  have key : ∀ (M N : Y.Modules) (hMN : M = N) (x : Γ(M, W)),
      (eqToHom hMN).app W x = 0 → x = 0 := by
    intro M N hMN x hx
    subst hMN
    exact hx
  exact key _ _ (gradedSymmetricAlgebra_obj_obj_X D d) (σ w) h4

end HodgeAtoms
