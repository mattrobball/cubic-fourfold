module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.chamberSemistableLocus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.isProjChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chamber_quotient_of_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartOpen_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartOpen_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chamberSemistable_invariant

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- Existence of the chamber quotient at one twist: given a proper invariant
morphism `p : X → Y` over `S` with trivial action on `Y`, a relatively ample line
bundle `L` on `X` with its untwisted linearization and the `r`-twisted
linearizations of its tensor powers, and one quasi-coherent graded
`𝒪_Y`-algebra `A` whose degree-`d` sections over an affine open `W` of `Y` are
included, by an injective ring-compatible map respecting restriction, as exactly
the `ρ_r`-invariant sections of `L^{⊗d}` over `p⁻¹(W)`, the relative Proj of `A`
is a quotient of the chamber semistable locus by the rank-one split torus: there
is an invariant morphism from the semistable locus to `Proj_Y(A)` over `Y` pulling
the standard chart of each positive-degree homogeneous section back to its
nonvanishing locus with the chart equations, whose source carries the restricted
action and which is an affine good quotient. -/
@[blueprint "chamber_quotient_exists"]
theorem chamberQuotient_exists
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y) (r : ℤ)
    (isProper_p : IsProper p.left)
    (_actionY_trivial :
      ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk y) =
        snd (splitTorusOver S (Fin 1)).X (Over.mk y))
    (p_invariant :
      ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x) ≫ p =
        snd (splitTorusOver S (Fin 1)).X (Over.mk x) ≫ p)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (relativelyAmple : IsSheafRelativelyAmple p.left lineBundle)
    (linearization :
      @CoherentLinearizationGeneral S (splitTorusOver S (Fin 1)).X inferInstance
        X x instX lineBundle.obj)
    (characterTwist : ∀ (d : ℕ),
      @CoherentLinearizationGeneral S (splitTorusOver S (Fin 1)).X inferInstance
        X x instX (TauCeti.tensorPow lineBundle.obj d))
    (characterTwist_spec :
      let G := (splitTorusOver S (Fin 1)).X
      let P : Scheme.{0} := (G ⊗ Over.mk x).left
      let a_X : P ⟶ X := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
      let q_X : P ⟶ X := (Over.forget S).map (snd G (Over.mk x))
      let π : P ⟶ G.left := (Over.forget S).map (fst G (Over.mk x))
      let GZ := (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X
      let CZ := MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 1 →₀ ℤ))
      let prZ : G.left ⟶ GZ.left :=
        ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app GZ).left
      let hG : GZ.left = Spec (CommRingCat.of CZ) :=
        TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
          (TauCeti.SplitTorus.characterGroup (Fin 1))
      ∀ (d : ℕ) (U : P.Opens)
        (m : Γ((Scheme.Modules.pullback a_X).obj (TauCeti.tensorPow lineBundle.obj d), U)),
        (pullbackTensorPowComparison q_X lineBundle.obj d).app U
          ((characterTwist d).pullbackIso.hom.app U m) =
          (let χ : CZ := MonoidAlgebra.single
            (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-((d : ℤ) * r))))
            (1 : ULift.{0} ℤ)
           let v := (TauCeti.tensorPowMap linearization.pullbackIso.hom d).app U
             ((pullbackTensorPowComparison a_X lineBundle.obj d).app U m)
           (P.presheaf.map U.leTop.op
             ((π ≫ prZ).appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of CZ)).inv χ))) • v))
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_injective : ∀ (W : Y.affineOpens) (d : ℕ),
      Function.Injective (sectionMap W d))
    (sectionMap_res : ∀ {W W' : Y.affineOpens} (h : W ≤ W') (d : ℕ)
      (s : A.obj.gradedSectionsGrading W'.1 d),
      let pX : X ⟶ Y := p.left
      sectionMap W d
        ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩ =
        (TauCeti.tensorPow lineBundle.obj d).presheaf.map
          (homOfLE (Set.preimage_mono h : pX ⁻¹ᵁ W.1 ≤ pX ⁻¹ᵁ W'.1)).op
          (sectionMap W' d s))
    (sectionMap_range_iff_invariant : ∀ (W : Y.affineOpens) (d : ℕ)
      (s : Γ(TauCeti.tensorPow lineBundle.obj d, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)),
      s ∈ Set.range (sectionMap W d) ↔
        (let G := (splitTorusOver S (Fin 1)).X
         let pX : X ⟶ Y := p.left
         let a_X : (G ⊗ Over.mk x).left ⟶ X :=
           (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
         let q_X : (G ⊗ Over.mk x).left ⟶ X :=
           (Over.forget S).map (snd G (Over.mk x))
         let hpre : q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) ≤ a_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) :=
           (congrArg (fun f : (G ⊗ Over.mk x) ⟶ Over.mk y =>
             (f.left : (G ⊗ Over.mk x).left ⟶ Y) ⁻¹ᵁ W.1) p_invariant).symm.le
         (characterTwist d).pullbackIso.hom.app (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1))
           (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1)
             (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre s) =
           Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1) s))
    (sectionMap_one : ∀ (W : Y.affineOpens),
      sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s))) :
    Nonempty (let G := (splitTorusOver S (Fin 1)).X
    let f := fun W d s => sectionMap W d s
    let U := chamberSemistableLocus p.left lineBundle A f
    let P := Over.mk (U.ι ≫ x)
    let Q := Over.mk (A.obj.relativeProjToBase ≫ y)
    let i : P ⟶ Over.mk x := Over.homMk U.ι (by rfl)
    { q : P ⟶ Q //
      q.left ≫ A.obj.relativeProjToBase = U.ι ≫ p.left ∧
      IsChamberQuotientOnCharts p.left lineBundle A f q.left ∧
      ∃ act : ModObj G P,
        act.smul ≫ i = (G ◁ i) ≫ ModObj.smul (M := G) (X := Over.mk x) ∧
        ∃ hq : act.smul ≫ q = snd G P ≫ q,
          affineGoodQuotient G P Q act q hq }) := by
  let I := Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d), A.obj.gradedSectionsGrading W.1 d
  choose φr hinj0 hfirst0 hF0 heq0 using
    IsProjChart.exists_ring x y p isProper_p lineBundle A sectionMap sectionMap_injective
      sectionMap_one sectionMap_mul
  have hinj := fun i : I => hinj0 i.1 i.2.1 i.2.2.1 i.2.2.2
  have hfirst := fun i : I => hfirst0 i.1 i.2.1 i.2.2.1 i.2.2.2
  have hF := fun i : I => hF0 i.1 i.2.1 i.2.2.1 i.2.2.2
  have hz := fun i : I =>
    IsProjChart.comp_base x y p lineBundle A sectionMap sectionMap_one sectionMap_mul
      i.1 i.2.1 i.2.2.1 i.2.2.2 _ (hF i)
  have hagree := chartFamily_agree x y p isProper_p lineBundle A sectionMap
    sectionMap_injective sectionMap_res sectionMap_one sectionMap_mul _ hF
  have hpre := chartFamily_preimage x y p isProper_p lineBundle A sectionMap
    sectionMap_injective sectionMap_res sectionMap_one sectionMap_mul _ hF
  have hrange := fun i : I => mem_range_chartRingHom_iff (x := x) (y := y) (p := p) (r := r)
    (isProper_p := isProper_p) (p_invariant := p_invariant)
    (lineBundle := lineBundle) (linearization := linearization)
    (characterTwist := characterTwist) (characterTwist_spec := characterTwist_spec)
    (A := A) (sectionMap := sectionMap)
    (sectionMap_range_iff_invariant := sectionMap_range_iff_invariant)
    (sectionMap_one := sectionMap_one) (sectionMap_mul := sectionMap_mul)
    (W := i.1) (d := i.2.1) (s := i.2.2.2) (φring := φr i.1 i.2.1 i.2.2.1 i.2.2.2)
    (hφring := hfirst i)
  have hUaff := fun i : I =>
    chartOpen_isAffineOpen x y p isProper_p lineBundle relativelyAmple A sectionMap
      i.1 i.2.1 i.2.2.1 i.2.2.2
  have hUinv := fun i : I =>
    chartOpen_invariant x y p p_invariant lineBundle characterTwist A sectionMap
      sectionMap_range_iff_invariant i.1 i.2.1 i.2.2.2
  have hVinv := chamberSemistable_invariant x y p p_invariant lineBundle characterTwist A
    sectionMap sectionMap_range_iff_invariant
  exact nonempty_chamberQuotient_of_charts x y p.left (Over.w p) lineBundle A
    (fun W d s => sectionMap W d s) φr hVinv hUinv hUaff hinj hrange hz hagree hpre heq0

end HodgeAtoms
