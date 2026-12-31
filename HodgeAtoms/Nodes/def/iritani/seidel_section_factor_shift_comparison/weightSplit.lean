module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.dual_weight_support
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.comodule_weight_support
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedConormalModule

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- The scalar multiplying pulled-back sections along the trivial-action projection `G × X ⟶ X`,
given by the character `b` of the split torus. -/
def characterWeightSectionScalar {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (b : ℤ) (U : X.Opens) :
    Γ((G[R] ⊗ Over.mk p).left,
      ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U) :=
  let q := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
  ((G[R] ⊗ Over.mk p).left).presheaf.map (q ⁻¹ᵁ U).leTop.op
    ((show ((G[R] ⊗ Over.mk p).left ⟶ (G[R]).left) from
        (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
      ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
          (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv
          (MonoidAlgebra.single (χ b) (1 : R))))

/-- If a linearized sheaf splits as a finite direct sum of weight parts, and the linearization
acts on each part by the corresponding character, then the character-weight decomposition has
zero summands outside the set of weights and is isomorphic to the given parts on the weights. -/
theorem characterWeightSummand_of_split
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (S : Finset ℤ)
    (Eb : ℤ → X.Modules)
    (incl : ∀ b, Eb b ⟶ E)
    (proj : ∀ b, E ⟶ Eb b)
    (hsplit : ∀ b ∈ S, incl b ≫ proj b = 𝟙 (Eb b))
    (horth : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → incl b ≫ proj c = 0)
    (hdecomp : ∑ b ∈ S, proj b ≫ incl b = 𝟙 E)
    (hchar : ∀ b ∈ S, ∀ (U : X.Opens), IsAffineOpen U → ∀ t : Γ(Eb b, U),
      let q := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
      L.pullbackIso.hom.app (q ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U)
            (q.pullbackSections E U (Scheme.Modules.Hom.app (incl b) U t))) =
        characterWeightSectionScalar p b U •
          q.pullbackSections E U (Scheme.Modules.Hom.app (incl b) U t)) :
    (∀ c ∉ S, IsZero ((D.summand c).toSheafOfModules)) ∧
      (∀ c ∈ S, Nonempty ((D.summand c).toSheafOfModules ≅ Eb c)) := by
  classical
  let q := (Over.forget (S[R])).map (snd (G[R]) (Over.mk p))
  letI : X.Over (S[R]) := ⟨p⟩
  letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
    letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  obtain ⟨ρ, κ, hκ1, hκ2, hκ3, hκ4⟩ := D.on_affines
  have hχ_inj : Function.Injective
      (fun b : ℤ => (χ b : TauCeti.SplitTorus.characterGroup (Fin 1))) := by
    intro a b h
    have h' : (Finsupp.single (0 : Fin 1) a : Fin 1 →₀ ℤ) =
        Finsupp.single (0 : Fin 1) b := Multiplicative.ofAdd.injective h
    have h'' := congrArg (fun f : Fin 1 →₀ ℤ => f 0) h'
    simpa using h''
  have hsum_eval : ∀ (U : X.Opens) (m : Γ(E, U)) (T : Finset ℤ) (f : ℤ → (E ⟶ E)),
      Scheme.Modules.Hom.app (∑ b ∈ T, f b) U m =
        ∑ b ∈ T, Scheme.Modules.Hom.app (f b) U m := by
    intro U m T f
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, Scheme.Modules.Hom.zero_app]
      exact AddCommGrpCat.zero_apply _ _ _
    | insert b T hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, Scheme.Modules.Hom.add_app,
        AddCommGrpCat.hom_add_apply, ih]
  have hdecomp_app : ∀ (U : X.Opens) (m : Γ(E, U)),
      m = ∑ b ∈ S, Scheme.Modules.Hom.app (incl b) U
        (Scheme.Modules.Hom.app (proj b) U m) := by
    intro U m
    have h1 : Scheme.Modules.Hom.app (∑ b ∈ S, proj b ≫ incl b) U =
        Scheme.Modules.Hom.app (𝟙 E) U := by rw [hdecomp]
    have h1m := congrArg (fun f => f m) h1
    rw [hsum_eval U m S (fun b => proj b ≫ incl b)] at h1m
    rw [Scheme.Modules.Hom.id_app] at h1m
    have hdecomp_m : m = ∑ b ∈ S,
        Scheme.Modules.Hom.app (proj b ≫ incl b) U m := by
      simpa using h1m.symm
    calc
      m = ∑ b ∈ S, Scheme.Modules.Hom.app (proj b ≫ incl b) U m := hdecomp_m
      _ = ∑ b ∈ S, Scheme.Modules.Hom.app (incl b) U
            (Scheme.Modules.Hom.app (proj b) U m) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Scheme.Modules.Hom.comp_app]
        rfl
  -- Part 1: vanishing outside `S`.
  have hzero : ∀ c ∉ S, IsZero ((D.summand c).toSheafOfModules) := by
    intro c hc
    refine characterWeightSummand_isZero_of_weight_eq_zero p E L haq D c ?_
    intro U hU m
    let Ua : {V : X.Opens // IsAffineOpen V} := ⟨U, hU⟩
    letI : Module R ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) :=
      letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
    letI := ρ Ua
    have hweightProj_of_char : ∀ (b : ℤ) (t : Γ(Eb b, U)), b ∈ S →
        TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
          ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c) (Scheme.Modules.Hom.app (incl b) U t) =
          if b = c then Scheme.Modules.Hom.app (incl b) U t else 0 := by
      intro b t hb
      have hchar' := hchar b hb U hU t
      have hcoact : (ρ Ua).coact (Scheme.Modules.Hom.app (incl b) U t) =
          (show ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) from Scheme.Modules.Hom.app (incl b) U t) ⊗ₜ[R]
            (MonoidAlgebra.single (χ b) (1 : R) : H[R]) := by
        apply (κ Ua).injective
        rw [hκ2 Ua (Scheme.Modules.Hom.app (incl b) U t)]
        rw [show L.pullbackIso.hom.app (q ⁻¹ᵁ U)
            (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U)
              (q.pullbackSections E U (Scheme.Modules.Hom.app (incl b) U t))) =
            characterWeightSectionScalar p b U •
              q.pullbackSections E U (Scheme.Modules.Hom.app (incl b) U t) from hchar']
        exact (hκ1 Ua (Scheme.Modules.Hom.app (incl b) U t)
          (MonoidAlgebra.single (χ b) (1 : R))).symm
      have hmem : Scheme.Modules.Hom.app (incl b) U t ∈
          TauCeti.Comodule.weightSpace R (TauCeti.SplitTorus.characterGroup (Fin 1))
            ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ b) := (TauCeti.Comodule.mem_weightSpace (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua))).mpr hcoact
      by_cases hbc : b = c
      · subst hbc
        rw [if_pos rfl]
        exact TauCeti.Comodule.weightProj_of_mem (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua)) hmem
      · rw [if_neg hbc]
        have hne : (χ c : TauCeti.SplitTorus.characterGroup (Fin 1)) ≠
            (χ b : TauCeti.SplitTorus.characterGroup (Fin 1)) :=
          fun h => hbc (hχ_inj h).symm
        exact TauCeti.Comodule.weightProj_of_mem_of_ne
          (G := TauCeti.SplitTorus.characterGroup (Fin 1)) (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua)) hne hmem
    have hsum_lin : ∀ T : Finset ℤ,
        TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
          ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c) (∑ b ∈ T, Scheme.Modules.Hom.app (incl b) U
            (Scheme.Modules.Hom.app (proj b) U m)) =
          ∑ b ∈ T, TauCeti.Comodule.weightProj R
            (TauCeti.SplitTorus.characterGroup (Fin 1)) ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c)
            (Scheme.Modules.Hom.app (incl b) U
              (Scheme.Modules.Hom.app (proj b) U m)) := by
      intro T
      exact map_sum (TauCeti.Comodule.weightProj R
        (TauCeti.SplitTorus.characterGroup (Fin 1)) ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c))
        (fun b : ℤ => Scheme.Modules.Hom.app (incl b) U
          (Scheme.Modules.Hom.app (proj b) U m)) T
    have hz0 : TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
        ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c) m = 0 := by
      have h1 := congrArg (fun x => TauCeti.Comodule.weightProj R
        (TauCeti.SplitTorus.characterGroup (Fin 1)) ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c) x)
        (hdecomp_app U m)
      have h3 : (∑ b ∈ S, TauCeti.Comodule.weightProj R
          (TauCeti.SplitTorus.characterGroup (Fin 1)) ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c)
          (Scheme.Modules.Hom.app (incl b) U
            (Scheme.Modules.Hom.app (proj b) U m))) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [hweightProj_of_char b (Scheme.Modules.Hom.app (proj b) U m) hb]
        by_cases hbc : b = c
        · exact absurd (hbc ▸ hb) hc
        · rw [if_neg hbc]
          rfl
      exact h1.trans ((hsum_lin S).trans h3)
    have hz := hκ4 c Ua m
    rw [hz, hz0]
    rfl
  have hnonzero : ∀ c ∈ S, Nonempty ((D.summand c).toSheafOfModules ≅ Eb c) := by
    intro c hc
    let f : Eb c ⟶ (D.summand c).toSheafOfModules := incl c ≫ D.projection c
    let g : (D.summand c).toSheafOfModules ⟶ Eb c := (D.summand c).ι ≫ proj c
    have hfg : f ≫ g = 𝟙 (Eb c) := by
      apply Stacks.AlgebraicGeometry.Scheme.Modules.hom_ext_of_val_app_affineOpens
      intro U
      ext t
      change Scheme.Modules.Hom.app (f ≫ g) U.1 t =
        Scheme.Modules.Hom.app (𝟙 (Eb c)) U.1 t
      let Ua : {V : X.Opens // IsAffineOpen V} := ⟨U.1, U.2⟩
      letI : Module R ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) :=
        letI : Module Γ(X, U.1) (E.val.obj (op U.1)) := (E.val.obj (op U.1)).isModule
        Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U.1)).hom
      letI := ρ Ua
      have hproj_incl : Scheme.Modules.Hom.app (D.summand c).ι U.1
          (Scheme.Modules.Hom.app (D.projection c) U.1
            (Scheme.Modules.Hom.app (incl c) U.1 t)) =
          Scheme.Modules.Hom.app (incl c) U.1 t := by
        rw [hκ4 c Ua (Scheme.Modules.Hom.app (incl c) U.1 t)]
        have hchar' := hchar c hc U.1 U.2 t
        have hcoact : (ρ Ua).coact (Scheme.Modules.Hom.app (incl c) U.1 t) =
            (show ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) from Scheme.Modules.Hom.app (incl c) U.1 t) ⊗ₜ[R]
              (MonoidAlgebra.single (χ c) (1 : R) : H[R]) := by
          apply (κ Ua).injective
          rw [hκ2 Ua (Scheme.Modules.Hom.app (incl c) U.1 t)]
          rw [show L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
              (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
                (q.pullbackSections E U.1 (Scheme.Modules.Hom.app (incl c) U.1 t))) =
              characterWeightSectionScalar p c U.1 •
                q.pullbackSections E U.1 (Scheme.Modules.Hom.app (incl c) U.1 t) from hchar']
          exact (hκ1 Ua (Scheme.Modules.Hom.app (incl c) U.1 t)
            (MonoidAlgebra.single (χ c) (1 : R))).symm
        have hmem : Scheme.Modules.Hom.app (incl c) U.1 t ∈
            TauCeti.Comodule.weightSpace R (TauCeti.SplitTorus.characterGroup (Fin 1))
              ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c) := (TauCeti.Comodule.mem_weightSpace (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua))).mpr hcoact
        exact TauCeti.Comodule.weightProj_of_mem (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua)) hmem
      have hnat : Scheme.Modules.Hom.app (f ≫ g) U.1 t =
          Scheme.Modules.Hom.app (proj c) U.1
            (Scheme.Modules.Hom.app (D.summand c).ι U.1
              (Scheme.Modules.Hom.app (D.projection c) U.1
                (Scheme.Modules.Hom.app (incl c) U.1 t))) := by
        change (Scheme.Modules.Hom.app (incl c) U.1 ≫
            Scheme.Modules.Hom.app (D.projection c) U.1 ≫
            Scheme.Modules.Hom.app (D.summand c).ι U.1 ≫
            Scheme.Modules.Hom.app (proj c) U.1) t = _
        rfl
      rw [hnat, hproj_incl]
      have hsp := congrArg (fun φ : Eb c ⟶ Eb c => Scheme.Modules.Hom.app φ U.1 t) (hsplit c hc)
      rw [Scheme.Modules.Hom.comp_app] at hsp
      change Scheme.Modules.Hom.app (proj c) U.1
        (Scheme.Modules.Hom.app (incl c) U.1 t) =
        Scheme.Modules.Hom.app (𝟙 (Eb c)) U.1 t at hsp
      exact hsp
    have hgf : g ≫ f = 𝟙 ((D.summand c).toSheafOfModules) := by
      apply Stacks.AlgebraicGeometry.Scheme.Modules.hom_ext_of_val_app_affineOpens
      intro U
      ext z
      change Scheme.Modules.Hom.app (g ≫ f) U.1 z =
        Scheme.Modules.Hom.app (𝟙 ((D.summand c).toSheafOfModules)) U.1 z
      let Ua : {V : X.Opens // IsAffineOpen V} := ⟨U.1, U.2⟩
      letI : Module R ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) :=
        letI : Module Γ(X, U.1) (E.val.obj (op U.1)) := (E.val.obj (op U.1)).isModule
        Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U.1)).hom
      letI := ρ Ua
      let y : Γ(E, U.1) := Scheme.Modules.Hom.app (D.summand c).ι U.1 z
      have hleft : ∀ x : Γ((D.summand c).toSheafOfModules, U.1),
          Scheme.Modules.Hom.app (D.projection c) U.1
            (Scheme.Modules.Hom.app (D.summand c).ι U.1 x) = x := by
        intro x
        exact congrArg (fun φ : (D.summand c).toSheafOfModules ⟶
            (D.summand c).toSheafOfModules => Scheme.Modules.Hom.app φ U.1 x)
          (D.inclusion_projection c)
      have hy_fixed : TauCeti.Comodule.weightProj R
          (TauCeti.SplitTorus.characterGroup (Fin 1))
          ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c) y = y := by
        change TauCeti.Comodule.weightProj R
          (TauCeti.SplitTorus.characterGroup (Fin 1))
          ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua)
          (χ c) y = y
        have h := hκ4 c Ua y
        rw [← h]
        have hyz : Scheme.Modules.Hom.app (D.projection c) U.1 y = z := hleft z
        rw [hyz]
      have hweightProj_of_char : ∀ (b : ℤ) (t : Γ(Eb b, U.1)), b ∈ S →
          TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
            ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c)
            (Scheme.Modules.Hom.app (incl b) U.1 t) =
            if b = c then Scheme.Modules.Hom.app (incl b) U.1 t else 0 := by
        intro b t hb
        have hchar' := hchar b hb U.1 U.2 t
        have hcoact : (ρ Ua).coact (Scheme.Modules.Hom.app (incl b) U.1 t) =
            (show ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) from Scheme.Modules.Hom.app (incl b) U.1 t) ⊗ₜ[R]
              (MonoidAlgebra.single (χ b) (1 : R) : H[R]) := by
          apply (κ Ua).injective
          rw [hκ2 Ua (Scheme.Modules.Hom.app (incl b) U.1 t)]
          rw [show L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
              (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
                (q.pullbackSections E U.1 (Scheme.Modules.Hom.app (incl b) U.1 t))) =
              characterWeightSectionScalar p b U.1 •
                q.pullbackSections E U.1 (Scheme.Modules.Hom.app (incl b) U.1 t) from hchar']
          exact (hκ1 Ua (Scheme.Modules.Hom.app (incl b) U.1 t)
            (MonoidAlgebra.single (χ b) (1 : R))).symm
        have hmem : Scheme.Modules.Hom.app (incl b) U.1 t ∈
            TauCeti.Comodule.weightSpace R (TauCeti.SplitTorus.characterGroup (Fin 1))
              ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ b) := (TauCeti.Comodule.mem_weightSpace (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua))).mpr hcoact
        by_cases hbc : b = c
        · subst hbc
          rw [if_pos rfl]
          exact TauCeti.Comodule.weightProj_of_mem (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua)) hmem
        · rw [if_neg hbc]
          have hne : (χ c : TauCeti.SplitTorus.characterGroup (Fin 1)) ≠
              (χ b : TauCeti.SplitTorus.characterGroup (Fin 1)) :=
            fun h => hbc (hχ_inj h).symm
          exact TauCeti.Comodule.weightProj_of_mem_of_ne
            (G := TauCeti.SplitTorus.characterGroup (Fin 1)) (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua)) hne hmem
      have hsum_lin : ∀ T : Finset ℤ,
          TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
            ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c) (∑ b ∈ T, Scheme.Modules.Hom.app (incl b) U.1
              (Scheme.Modules.Hom.app (proj b) U.1 y)) =
            ∑ b ∈ T, TauCeti.Comodule.weightProj R
              (TauCeti.SplitTorus.characterGroup (Fin 1)) ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c)
              (Scheme.Modules.Hom.app (incl b) U.1
                (Scheme.Modules.Hom.app (proj b) U.1 y)) := by
        intro T
        exact map_sum (TauCeti.Comodule.weightProj R
          (TauCeti.SplitTorus.characterGroup (Fin 1)) ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c))
          (fun b : ℤ => Scheme.Modules.Hom.app (incl b) U.1
            (Scheme.Modules.Hom.app (proj b) U.1 y)) T
      have hsplit_weight :
          Scheme.Modules.Hom.app (incl c) U.1
            (Scheme.Modules.Hom.app (proj c) U.1 y) = y := by
        have hproj_eq : (∑ b ∈ S, TauCeti.Comodule.weightProj R
              (TauCeti.SplitTorus.characterGroup (Fin 1))
              ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c)
              (Scheme.Modules.Hom.app (incl b) U.1
                (Scheme.Modules.Hom.app (proj b) U.1 y))) = y := by
          have h1 := congrArg (fun x => TauCeti.Comodule.weightProj R
            (TauCeti.SplitTorus.characterGroup (Fin 1)) ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c) x)
            ((hdecomp_app U.1 y).symm)
          exact (hsum_lin S).symm.trans (h1.trans hy_fixed)
        have hcongr : (∑ b ∈ S, TauCeti.Comodule.weightProj R
              (TauCeti.SplitTorus.characterGroup (Fin 1))
              ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c)
              (Scheme.Modules.Hom.app (incl b) U.1
                (Scheme.Modules.Hom.app (proj b) U.1 y))) =
            ∑ b ∈ S, if b = c then
              Scheme.Modules.Hom.app (incl b) U.1
                (Scheme.Modules.Hom.app (proj b) U.1 y) else 0 := by
          refine Finset.sum_congr rfl fun b hb => ?_
          exact hweightProj_of_char b (Scheme.Modules.Hom.app (proj b) U.1 y) hb
        rw [hcongr, Finset.sum_eq_single c] at hproj_eq
        · rw [if_pos rfl] at hproj_eq
          exact hproj_eq
        · intro b hb hbc
          rw [if_neg hbc]
        · intro hcnot
          exact absurd hc hcnot
      have hL : Scheme.Modules.Hom.app (D.summand c).ι U.1
          (Scheme.Modules.Hom.app (g ≫ f) U.1 z) =
          Scheme.Modules.Hom.app (incl c) U.1
            (Scheme.Modules.Hom.app (proj c) U.1 y) := by
        have hcomp : Scheme.Modules.Hom.app (g ≫ f) U.1 z =
            Scheme.Modules.Hom.app (D.projection c) U.1
              (Scheme.Modules.Hom.app (incl c) U.1
                (Scheme.Modules.Hom.app (proj c) U.1 y)) := by
          change (Scheme.Modules.Hom.app (D.summand c).ι U.1 ≫
              Scheme.Modules.Hom.app (proj c) U.1 ≫
              Scheme.Modules.Hom.app (incl c) U.1 ≫
              Scheme.Modules.Hom.app (D.projection c) U.1) z = _
          rfl
        rw [hcomp]
        have hproj_incl_y : Scheme.Modules.Hom.app (D.summand c).ι U.1
            (Scheme.Modules.Hom.app (D.projection c) U.1
              (Scheme.Modules.Hom.app (incl c) U.1
                (Scheme.Modules.Hom.app (proj c) U.1 y))) =
            Scheme.Modules.Hom.app (incl c) U.1
              (Scheme.Modules.Hom.app (proj c) U.1 y) := by
          rw [hκ4 c Ua (Scheme.Modules.Hom.app (incl c) U.1
            (Scheme.Modules.Hom.app (proj c) U.1 y))]
          have hchar' := hchar c hc U.1 U.2 (Scheme.Modules.Hom.app (proj c) U.1 y)
          have hcoact : (ρ Ua).coact (Scheme.Modules.Hom.app (incl c) U.1
              (Scheme.Modules.Hom.app (proj c) U.1 y)) =
              (show ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) from Scheme.Modules.Hom.app (incl c) U.1
                (Scheme.Modules.Hom.app (proj c) U.1 y)) ⊗ₜ[R]
                (MonoidAlgebra.single (χ c) (1 : R) : H[R]) := by
            apply (κ Ua).injective
            rw [hκ2 Ua (Scheme.Modules.Hom.app (incl c) U.1
              (Scheme.Modules.Hom.app (proj c) U.1 y))]
            rw [show L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
                (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
                  (q.pullbackSections E U.1 (Scheme.Modules.Hom.app (incl c) U.1
                    (Scheme.Modules.Hom.app (proj c) U.1 y)))) =
                characterWeightSectionScalar p c U.1 •
                  q.pullbackSections E U.1 (Scheme.Modules.Hom.app (incl c) U.1
                    (Scheme.Modules.Hom.app (proj c) U.1 y)) from hchar']
            exact (hκ1 Ua (Scheme.Modules.Hom.app (incl c) U.1
              (Scheme.Modules.Hom.app (proj c) U.1 y))
              (MonoidAlgebra.single (χ c) (1 : R))).symm
          have hmem : Scheme.Modules.Hom.app (incl c) U.1
              (Scheme.Modules.Hom.app (proj c) U.1 y) ∈
              TauCeti.Comodule.weightSpace R (TauCeti.SplitTorus.characterGroup (Fin 1))
                ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua) (χ c) := (TauCeti.Comodule.mem_weightSpace (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua))).mpr hcoact
          exact TauCeti.Comodule.weightProj_of_mem (V := ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (op U.1)) Ua)) hmem
        exact hproj_incl_y
      have hgoal : Scheme.Modules.Hom.app (g ≫ f) U.1 z = z := by
        have hcancel := congrArg (Scheme.Modules.Hom.app (D.projection c) U.1)
          (hL.trans hsplit_weight)
        have hleft_y : Scheme.Modules.Hom.app (D.projection c) U.1 y = z := hleft z
        rw [hleft] at hcancel
        simpa [y, hleft_y] using hcancel
      have hid : Scheme.Modules.Hom.app (𝟙 ((D.summand c).toSheafOfModules)) U.1 z = z := rfl
      rw [hgoal]
      exact hid.symm
    exact ⟨g, f, hgf, hfg⟩
  exact ⟨hzero, hnonzero⟩

end HodgeAtoms
