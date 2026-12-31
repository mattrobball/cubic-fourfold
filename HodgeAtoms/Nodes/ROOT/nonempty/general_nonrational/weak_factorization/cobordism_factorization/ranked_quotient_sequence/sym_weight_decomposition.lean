module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.symmetric_weight_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.weight_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- When the two projections agree, the sections satisfying a character equation form a
submodule. -/
@[blueprint "HodgeAtoms.exists_sectionCharacterEquation_submodule"]
theorem exists_sectionCharacterEquation_submodule {P Y : Scheme.{0}} (q : P ⟶ Y)
    (M : Y.Modules) (N : P.Modules) (f g : (Scheme.Modules.pullback q).obj M ⟶ N) (W : Y.Opens)
    (c : Γ(P, q ⁻¹ᵁ W)) :
    ∃ K : Submodule Γ(Y, W) Γ(M, W),
      ∀ s, s ∈ K ↔ sectionCharacterEquation q q M N f g W c s := by
  refine ⟨{ carrier := {s | f.app (q ⁻¹ᵁ W) (q.pullbackSections M W s) =
              c • g.app (q ⁻¹ᵁ W) (q.pullbackSections M W s)}
            zero_mem' := by
              simp only [Set.mem_ofPred_eq, map_zero, smul_zero]
            add_mem' := fun {x y} hx hy => by
              simp only [Set.mem_ofPred_eq] at hx hy ⊢
              rw [map_add, map_add, map_add, hx, hy, smul_add]
            smul_mem' := fun r x hx => by
              simp only [Set.mem_ofPred_eq] at hx ⊢
              rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, hx,
                smul_comm] }, fun s => ?_⟩
  rw [sectionCharacterEquation_iff]
  constructor
  · intro hs
    exact ⟨le_rfl, by rw [Scheme.Hom.pullbackSectionsLE_self]; exact hs⟩
  · rintro ⟨h, hs⟩
    rw [Scheme.Hom.pullbackSectionsLE_self] at hs
    exact hs

/-- For a trivial action, the sections of a symmetric power with a given character form a
submodule. -/
@[blueprint "HodgeAtoms.exists_symmetricCoordinateWeight_submodule"]
theorem exists_symmetricCoordinateWeight_submodule {S Y : Scheme.{0}} {G : Over S} [GrpObj G]
    (y : Y ⟶ S) [ModObj G (Over.mk y)] (E : Y.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G) y E)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk y)) =
      (Over.forget S).map (snd G (Over.mk y)))
    (W : Y.Opens) (d : ℕ) (χ : Γ(G.left, ⊤)) :
    ∃ N : Submodule Γ(Y, W) Γ(((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj.X d, W),
      ∀ s, s ∈ N ↔ s ∈ symmetricCoordinateWeight y ⟨E, inferInstance⟩ L W d χ := by
  have key : ∀ (a q : (G ⊗ Over.mk y).left ⟶ Y), a = q →
      ∀ (f : (Scheme.Modules.pullback a).obj E ⟶ (Scheme.Modules.pullback q).obj E)
        (c : Γ((G ⊗ Over.mk y).left, q ⁻¹ᵁ W)),
      ∃ N : Submodule Γ(Y, W) Γ(((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj.X d, W),
        ∀ s, s ∈ N ↔ gradedSymmetricCharacterEquation a q ⟨E, inferInstance⟩ f W d c s := by
    intro a q ha f c
    subst ha
    obtain ⟨K, hK⟩ := exists_sectionCharacterEquation_submodule a _ _
      ((Scheme.Modules.pullbackSymmetricPowerComparison a d).app E ≫
        (SheafOfModules.symmetricPower _ d).map f)
      ((Scheme.Modules.pullbackSymmetricPowerComparison a d).app E) W c
    let Sd : Y.Modules := (SheafOfModules.symmetricPower Y.sheaf d).obj E
    let φ : ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj.X d ⟶ Sd :=
      eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ d)
    let ψ : Γ(((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj.X d, W) →ₗ[Γ(Y, W)]
        Γ(Sd, W) :=
      { toFun := fun s => φ.app W s
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun _ _ => Scheme.Modules.Hom.app_smul _ _ _ }
    refine ⟨Submodule.comap ψ K, fun s => ?_⟩
    rw [gradedSymmetricCharacterEquation_iff, symmetricPowerCharacterEquation_iff]
    exact hK (ψ s)
  obtain ⟨N, hN⟩ := key _ _ haq L.pullbackIso.hom
    (((G ⊗ Over.mk y).left).presheaf.map
      ((((Over.forget S).map (snd G (Over.mk y))) ⁻¹ᵁ W).leTop.op)
      (((Over.forget S).map (fst G (Over.mk y))).appTop χ))
  exact ⟨N, fun s => (hN s).trans (mem_symmetricCoordinateWeight_iff y ⟨E, inferInstance⟩ L W d χ s).symm⟩

/-- For a trivial torus action, every section of a symmetric power over an affine open is a
finite sum of sections with pure characters. -/
@[blueprint "HodgeAtoms.exists_finset_sum_symmetricCoordinateWeight"]
theorem exists_finset_sum_symmetricCoordinateWeight {R : Type} [CommRing R] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of R)) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (Spec (CommRingCat.of R))).map
        (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (Spec (CommRingCat.of R))).map (snd (G[R]) (Over.mk p)))
    (W : X.affineOpens) (d : ℕ)
    (a : Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X d, W.1)) :
    ∃ (t : Finset ℤ) (f : ℤ → Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X d, W.1)),
      (∀ b ∈ t, f b ∈ symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.1 d
        (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b)) ∧
      a = ∑ b ∈ t, f b := by
  let D : QuasicoherentSheaf X := ⟨E, inferInstance⟩
  let Wd := CharacterWeightDecomposition.ofLinearization p E L haq
  let e := gradedSymmetricAlgebraSectionsEquiv D W.2
  have hle : ((Over.forget (Spec (CommRingCat.of R))).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.1 ≤
      ((Over.forget (Spec (CommRingCat.of R))).map
        (ModObj.smul (M := G[R]) (X := Over.mk p))) ⁻¹ᵁ W.1 := by
    rw [haq]
  have mono : ∀ l : List (Σ b : ℤ, Γ((Wd.summand b).toSheafOfModules, W.1)),
      ∃ (n : ℕ) (z : Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1)), n = l.length ∧
        z ∈ symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.1 n
          (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ (l.map Sigma.fst).sum) ∧
        e ((l.map fun c => SymmetricAlgebra.ι Γ(X, W.1) Γ(E, W.1)
          (Scheme.Modules.Hom.app (Wd.summand c.1).ι W.1 c.2)).prod) =
          DirectSum.of (fun n => Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1)) n z := by
    intro l
    induction l with
    | nil =>
      refine ⟨0, GradedMonoid.GOne.one
        (A := fun n => Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1)), rfl,
        symmetricCoordinateWeight_one_mem_rankOne p D L W.1 hle, ?_⟩
      exact (map_one e).trans (DirectSum.one_def _)
    | cons c l ih =>
      obtain ⟨n, z, hn, hz, he⟩ := ih
      refine ⟨1 + n, GradedMonoid.GMul.mul
        (A := fun n => Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1))
        ((gradedSymmetricAlgebraXOneIso D).inv.app W.1
          (Scheme.Modules.Hom.app (Wd.summand c.1).ι W.1 c.2)) z,
        by rw [List.length_cons, hn, add_comm], ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons]
        exact symmetricCoordinateWeight_mul_mem_rankOne p D L W.1 W.2
          (summand_mem_symmetricCoordinateWeight_one p E L haq Wd ⟨W.1, W.2⟩ c.1 c.2) hz
      · have h1 : e (SymmetricAlgebra.ι Γ(X, W.1) Γ(E, W.1)
              (Scheme.Modules.Hom.app (Wd.summand c.1).ι W.1 c.2)) =
            DirectSum.of (fun n => Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1)) 1
              ((gradedSymmetricAlgebraXOneIso D).inv.app W.1
                (Scheme.Modules.Hom.app (Wd.summand c.1).ι W.1 c.2)) :=
          (congrArg e (HodgeAtoms.Stack.gradedSymmetricAlgebraSectionsEquiv_symm_of_one D W
            _).symm).trans (e.apply_symm_apply _)
        rw [List.map_cons, List.prod_cons]
        refine (map_mul e _ _).trans ?_
        exact (congrArg₂ (· * ·) h1 he).trans (DirectSum.of_mul_of _ _)
  have span : ∀ (w : ℤ) (x : SymmetricAlgebra Γ(X, W.1) Γ(E, W.1)),
      x ∈ weightMonomialSpan p E L haq Wd ⟨W.1, W.2⟩ d w →
      ∃ z, z ∈ symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.1 d
          (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ w) ∧
        e x = DirectSum.of (fun n => Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1)) d z := by
    intro w x hx
    obtain ⟨N, hN⟩ := exists_symmetricCoordinateWeight_submodule p E L haq W.1 d
      (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ w)
    refine Submodule.span_induction
      (p := fun x _ => ∃ z, z ∈ symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.1 d
          (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ w) ∧
        e x = DirectSum.of (fun n =>
          Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1)) d z)
      ?_ ?_ ?_ ?_ ((weightMonomialSpan_eq_span p E L haq Wd ⟨W.1, W.2⟩ d w).le hx)
    · intro x hx
      obtain ⟨l, hl, hw, rfl⟩ := hx
      obtain ⟨n, z, hn, hz, he⟩ := mono l
      obtain rfl : n = d := hn.trans hl
      exact ⟨z, hw ▸ hz, he⟩
    · exact ⟨0, (hN 0).1 N.zero_mem, (map_zero e).trans (map_zero _).symm⟩
    · intro x y _ _ hx hy
      obtain ⟨z₁, h₁, e₁⟩ := hx
      obtain ⟨z₂, h₂, e₂⟩ := hy
      exact ⟨z₁ + z₂, (hN _).1 (N.add_mem ((hN _).2 h₁) ((hN _).2 h₂)),
        (map_add e x y).trans ((congrArg₂ (· + ·) e₁ e₂).trans (map_add _ _ _).symm)⟩
    · intro r x _ hx
      obtain ⟨z, h, ez⟩ := hx
      refine ⟨r • z, (hN _).1 (N.smul_mem r ((hN _).2 h)), ?_⟩
      refine (map_smul e r x).trans ((congrArg (fun y => r • y) ez).trans ?_)
      exact (map_smul (DirectSum.lof Γ(X, W.1) ℕ
        (fun n => Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1)) d) r z).symm
  have hhom : e.symm (DirectSum.of (fun n => Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1))
        d a) ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W.1) Γ(E, W.1) d := by
    exact (congrArg (fun y => y ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, W.1)
      Γ(E, W.1) d) (gradedSymmetricAlgebraSectionsEquiv_symm_of D W.2 d a)).mpr
      (Subtype.property _)
  obtain ⟨t, Tw, hsum, hTw, -⟩ :=
    exists_weightMonomial_decomposition p E L haq Wd ⟨W.1, W.2⟩ hhom
  choose f hf hef using fun w => span w (Tw w) (hTw w)
  refine ⟨t, f, fun b _ => hf b, ?_⟩
  apply DirectSum.of_injective (β := fun n => Γ(((gradedSymmetricAlgebra X).obj ⟨E, inferInstance⟩).obj.X n, W.1)) d
  rw [map_sum]
  refine (e.apply_symm_apply _).symm.trans ?_
  refine (congrArg e hsum).trans ?_
  refine (map_sum e _ _).trans ?_
  exact Finset.sum_congr rfl fun w _ => hef w

end HodgeAtoms
