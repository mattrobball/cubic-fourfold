module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.twisted_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorCompat

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

/-- The tensor product of sections is linear in the second factor. -/
theorem tmulRight_smul_section {X : Scheme.{0}} (F L : X.Modules) {U : X.Opens}
    (c : Γ(X, U)) (e : Γ(L, U)) (t : Γ(F, U)) :
    tmulRight F (c • e) t = c • tmulRight F e t := by
  have key : ∀ {R : CommRingCat.{0}} {A B C : ModuleCat.{0} R} (f : A ⊗ B ⟶ C) (r : R) (x : A)
      (y : B), f (x ⊗ₜ[R] (r • y)) = r • f (x ⊗ₜ[R] y) := by
    intro R A B C f r x y
    rw [TensorProduct.tmul_smul]
    exact f.hom.map_smul r _
  rw [tmulRight_apply, tmulRight_apply]
  exact key (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) F L) c t e

/-- Weights add under multiplication. Let `a, q : P ⟶ X`, let `ψM, ψN, ψT` compare the pullbacks
along `a` with the pullbacks along `q`, and let `tm : M ⊗ N ⟶ T` be compatible with them. If the
sections `s` and `t` are multiplied by `c` and `d`, their product is multiplied by `c * d`. -/
theorem app_pullbackSectionsLE_mul_of_smul {P X : Scheme.{0}} {a q : P ⟶ X} {M N T : X.Modules}
    (tm : M ⊗ N ⟶ T)
    (ψM : (pullback a).obj M ⟶ (pullback q).obj M)
    (ψN : (pullback a).obj N ⟶ (pullback q).obj N)
    (ψT : (pullback a).obj T ⟶ (pullback q).obj T)
    (hc : (pullback a).map tm ≫ ψT =
      Functor.OplaxMonoidal.δ (pullback a) M N ≫ (ψM ⊗ₘ ψN) ≫
        inv (Functor.OplaxMonoidal.δ (pullback q) M N) ≫ (pullback q).map tm)
    (U : X.Opens) (hU : q ⁻¹ᵁ U ≤ a ⁻¹ᵁ U) (c d : Γ(P, q ⁻¹ᵁ U)) (s : Γ(M, U)) (t : Γ(N, U))
    (hs : ψM.app (q ⁻¹ᵁ U) (a.pullbackSectionsLE M U (q ⁻¹ᵁ U) hU s) =
      c • q.pullbackSections M U s)
    (ht : ψN.app (q ⁻¹ᵁ U) (a.pullbackSectionsLE N U (q ⁻¹ᵁ U) hU t) =
      d • q.pullbackSections N U t) :
    ψT.app (q ⁻¹ᵁ U) (a.pullbackSectionsLE T U (q ⁻¹ᵁ U) hU (tm.app U (tmulRight M t s))) =
      (c * d) • q.pullbackSections T U (tm.app U (tmulRight M t s)) := by
  have hδ (g : P ⟶ X) (V : P.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
      (Functor.OplaxMonoidal.δ (pullback g) M N).app V
        (g.pullbackSectionsLE (M ⊗ N) U V hV (tmulRight M t s)) =
      tmulRight ((pullback g).obj M) (g.pullbackSectionsLE N U V hV t)
        (g.pullbackSectionsLE M U V hV s) := by
    rw [pullbackSectionsLE_tmulRight, ← ConcreteCategory.comp_apply, ← Hom.comp_app,
      Functor.Monoidal.μ_δ, Hom.id_app, ConcreteCategory.id_apply]
  have hq := hδ q (q ⁻¹ᵁ U) le_rfl
  simp only [Scheme.Hom.pullbackSectionsLE_self] at hq
  have h1 : (ψM ⊗ₘ ψN).app (q ⁻¹ᵁ U) ((Functor.OplaxMonoidal.δ (pullback a) M N).app (q ⁻¹ᵁ U)
        (a.pullbackSectionsLE (M ⊗ N) U (q ⁻¹ᵁ U) hU (tmulRight M t s))) =
      (Functor.OplaxMonoidal.δ (pullback q) M N).app (q ⁻¹ᵁ U)
        ((c * d) • q.pullbackSections (M ⊗ N) U (tmulRight M t s)) := by
    rw [hδ a, tensorHom_app_tmulRight, hs, ht, _root_.map_smul, tmulRight_smul_section, smul_smul,
      Hom.app_smul, hq]
  have h2 := congrArg (fun f => f.app (q ⁻¹ᵁ U)
    (a.pullbackSectionsLE (M ⊗ N) U (q ⁻¹ᵁ U) hU (tmulRight M t s))) hc
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h2
  rw [Scheme.Hom.pullbackSectionsLE_naturality, h1] at h2
  refine h2.trans ?_
  rw [← ConcreteCategory.comp_apply (Hom.app (Functor.OplaxMonoidal.δ (pullback q) M N) _),
    ← Hom.comp_app, IsIso.hom_inv_id, Hom.id_app, ConcreteCategory.id_apply, Hom.app_smul,
    Scheme.Hom.pullbackSections_naturality]

/-- The untwisted linearizations of the tensor powers of the line bundle of a chamber respect the
multiplication of tensor powers. -/
theorem RelativeGitChamber.characterTwist_zero_map_tensorPowAddIso {S X Y : Scheme.{0}}
    {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    (chamber : RelativeGitChamber x y p) (n m : ℕ) :
    let G := (splitTorusOver S (Fin 1)).X
    let P : Scheme.{0} := (G ⊗ Over.mk x).left
    let a : P ⟶ X := (Over.forget _).map (ModObj.smul (M := G) (X := Over.mk x))
    let q : P ⟶ X := (Over.forget _).map (snd G (Over.mk x))
    let L := chamber.lineBundle.obj
    (pullback a).map (TauCeti.tensorPowAddIso L n m).hom ≫
        (chamber.characterTwist 0 (m + n)).pullbackIso.hom =
      Functor.OplaxMonoidal.δ (pullback a) (TauCeti.tensorPow L n) (TauCeti.tensorPow L m) ≫
        ((chamber.characterTwist 0 n).pullbackIso.hom ⊗ₘ
          (chamber.characterTwist 0 m).pullbackIso.hom) ≫
        inv (Functor.OplaxMonoidal.δ (pullback q) (TauCeti.tensorPow L n)
          (TauCeti.tensorPow L m)) ≫
        (pullback q).map (TauCeti.tensorPowAddIso L n m).hom := by
  intro G P a q L
  let π : P ⟶ G.left := (Over.forget _).map (fst G (Over.mk x))
  let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app
    (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
  let ψ (d : ℕ) : (pullback a).obj (TauCeti.tensorPow L d) ≅
      (pullback q).obj (TauCeti.tensorPow L d) := (chamber.characterTwist 0 d).pullbackIso
  have hmul := (characterTwistedFamily_unit_mul L chamber.linearization.pullbackIso
    (π ≫ prZ) 0 ψ (fun d U s => chamber.characterTwist_spec 0 d U s)).2 n m
  have hcast : ∀ (k l : ℕ) (h : k = l),
      (pullback a).map (eqToHom (congrArg (TauCeti.tensorPow L) h)) ≫ (ψ l).hom =
        (ψ k).hom ≫ (pullback q).map (eqToHom (congrArg (TauCeti.tensorPow L) h)) := by
    rintro k _ rfl
    simp
  rw [HilbertGraph.tensorMul_def, Functor.map_comp, Functor.map_comp, Category.assoc,
    hcast _ _ (Nat.add_comm m n)] at hmul
  rw [← cancel_mono ((pullback q).map
    (eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm m n))))]
  simpa only [Category.assoc] using hmul

/-- Weights of sections of the powers of the line bundle of a chamber add under multiplication. -/
@[blueprint "chamber_weight_product"]
theorem RelativeGitChamber.weight_tensorPow_mul {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    (chamber : RelativeGitChamber x y p) (U : X.Opens) (m n : ℕ) (w w' : ℤ)
    (u : Γ(TauCeti.tensorPow chamber.lineBundle.obj m, U))
    (v : Γ(TauCeti.tensorPow chamber.lineBundle.obj n, U)) :
    let G := (splitTorusOver S (Fin 1)).X
    let P : Scheme.{0} := (G ⊗ Over.mk x).left
    let a_X : P ⟶ X := (Over.forget _).map (ModObj.smul (M := G) (X := Over.mk x))
    let q_X : P ⟶ X := (Over.forget _).map (snd G (Over.mk x))
    let π : P ⟶ G.left := (Over.forget _).map (fst G (Over.mk x))
    let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app
      (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
    ∀ hpre : q_X ⁻¹ᵁ U ≤ a_X ⁻¹ᵁ U,
      (chamber.characterTwist 0 m).pullbackIso.hom.app (q_X ⁻¹ᵁ U)
          (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow chamber.lineBundle.obj m)
            U (q_X ⁻¹ᵁ U) hpre u) =
        rankOneTorusCharacterOnOpen (π ≫ prZ) (q_X ⁻¹ᵁ U) w •
          Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow chamber.lineBundle.obj m) U u →
      (chamber.characterTwist 0 n).pullbackIso.hom.app (q_X ⁻¹ᵁ U)
          (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow chamber.lineBundle.obj n)
            U (q_X ⁻¹ᵁ U) hpre v) =
        rankOneTorusCharacterOnOpen (π ≫ prZ) (q_X ⁻¹ᵁ U) w' •
          Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow chamber.lineBundle.obj n) U v →
      let uv : Γ(TauCeti.tensorPow chamber.lineBundle.obj (m + n), U) :=
        (TauCeti.tensorPowAddIso chamber.lineBundle.obj n m).hom.app U
          (tmulRight (TauCeti.tensorPow chamber.lineBundle.obj n)
            (L := TauCeti.tensorPow chamber.lineBundle.obj m) u v)
      (chamber.characterTwist 0 (m + n)).pullbackIso.hom.app (q_X ⁻¹ᵁ U)
          (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow chamber.lineBundle.obj (m + n))
            U (q_X ⁻¹ᵁ U) hpre uv) =
        rankOneTorusCharacterOnOpen (π ≫ prZ) (q_X ⁻¹ᵁ U) (w + w') •
          Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow chamber.lineBundle.obj (m + n))
            U uv := by
  intro G P a_X q_X π prZ hpre hu hv uv
  rw [add_comm w w', rankOneTorusCharacterOnOpen_add]
  exact app_pullbackSectionsLE_mul_of_smul (TauCeti.tensorPowAddIso chamber.lineBundle.obj n m).hom
    _ _ _ (chamber.characterTwist_zero_map_tensorPowAddIso n m) U hpre _ _ v u hv hu

end HodgeAtoms
