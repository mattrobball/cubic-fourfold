module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Presheaf

@[expose] public noncomputable section

open CategoryTheory Opposite CategoryTheory.Limits

universe w

namespace HodgeAtoms.Stack

/-- Under the usual hypotheses for the site morphism `f_u` — limit
preservation by `u`, chart compatibility along `p` and `q`, continuity of
`q` for an auxiliary topology on the chart category, cover-density of `p`,
and local lifting of sections of values of `u` through charts in the
target site (no cover-density of `q` is assumed) — the covering
conditions of `f_u` hold. Step of `big_flat_small_etale_geometric_morphism`. -/
@[blueprint "big_flat_small_u_covering"]
theorem bigFlatSmallUCovering {C D E : Type w} [Category.{w} C] [Category.{w} D]
    [Category.{w} E] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (JE : GrothendieckTopology E) (p : E ⥤ C) (q : E ⥤ D)
    (u : C ⥤ Sheaf K (Type w)) [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u] [p.IsCoverDense J]
    (hChart : (p ⋙ u) ≅ (q ⋙ yoneda) ⋙ (presheafToSheaf K (Type w)))
    (hCont : q.IsContinuous JE K)
    (hLocalTerm : ∀ Y : D, ∃ T : Sieve Y, T ∈ K Y ∧
      ∀ (Y' : D) (a : Y' ⟶ Y), T.arrows a →
        ∃ e : E, Nonempty ((((sheafToPresheaf K (Type w)).obj (u.obj (p.obj e))).obj
          (op Y'))))
    (hLocalSieve : ∀ (e : E) (T : Sieve (p.obj e)), T ∈ J (p.obj e) →
      ∀ (Y : D) (s : (((sheafToPresheaf K (Type w)).obj (u.obj (p.obj e))).obj (op Y))),
        ∃ T' : Sieve Y, T' ∈ K Y ∧
        ∀ (Y' : D) (a : Y' ⟶ Y), T'.arrows a →
          ∃ (d : C) (b : d ⟶ p.obj e), T.arrows b ∧
            ∃ s' : (((sheafToPresheaf K (Type w)).obj (u.obj d)).obj (op Y')),
              (((sheafToPresheaf K (Type w)).map (u.map b)).app (op Y')) s' =
                (((sheafToPresheaf K (Type w)).obj (u.obj (p.obj e))).map (op a)) s)
    (hLocalChart : ∀ (c : C) (Y : D)
      (s : (((sheafToPresheaf K (Type w)).obj (u.obj c)).obj (op Y))),
        ∃ T' : Sieve Y, T' ∈ K Y ∧
        ∀ (Y' : D) (a : Y' ⟶ Y), T'.arrows a →
          ∃ (e : E) (b : p.obj e ⟶ c),
            ∃ s' : (((sheafToPresheaf K (Type w)).obj (u.obj (p.obj e))).obj (op Y')),
              (((sheafToPresheaf K (Type w)).map (u.map b)).app (op Y')) s' =
                (((sheafToPresheaf K (Type w)).obj (u.obj c)).map (op a)) s) :
    (∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun
        (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1)) ∧
    Epi (Sigma.desc fun c : C => terminal.from (u.obj c)) := by
  refine ⟨?_, ?_⟩
  · intro c S hS
    haveI : Sheaf.IsLocallySurjective (Sigma.desc fun
        (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1) := by
      constructor
      intro Y s
      obtain ⟨T1, hT1, h1⟩ := hLocalChart c Y s
      refine K.transitive hT1 _ ?_
      intro Y' a ha
      obtain ⟨e, b, se, hse⟩ := h1 Y' a ha
      have hPb : (S.pullback b) ∈ J (p.obj e) := J.pullback_stable b hS
      obtain ⟨T2, hT2, h2⟩ := hLocalSieve e (S.pullback b) hPb Y' se
      rw [Presheaf.pullback_imageSieve]
      refine K.superset_covering ?_ hT2
      intro Y'' a2 ha2
      obtain ⟨d, b2, hb2, s'', hs''⟩ := h2 Y'' a2 ha2
      have hb2' : S.arrows (b2 ≫ b) := hb2
      let i : Σ d : C, { a : d ⟶ c // S.arrows a } := ⟨d, ⟨b2 ≫ b, hb2'⟩⟩
      let t := (((sheafToPresheaf K (Type w)).map
        (Sigma.ι (fun i : Σ d : C, { a : d ⟶ c // S.arrows a } => u.obj i.1) i)).app
          (op Y'')) s''
      refine ⟨t, ?_⟩
      have hcomp : Sigma.ι (fun i : Σ d : C, { a : d ⟶ c // S.arrows a } => u.obj i.1) i ≫
          (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1) =
          u.map (b2 ≫ b) := Sigma.ι_comp_desc _ i
      have key1 : ((Sigma.desc fun
            (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1).hom.app (op Y'')) t =
          (((sheafToPresheaf K (Type w)).map (u.map b)).app (op Y''))
            ((((sheafToPresheaf K (Type w)).map (u.map b2)).app (op Y'')) s'') := by
        show (((sheafToPresheaf K (Type w)).map (Sigma.desc fun
            (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1)).app (op Y'')) t =
          (((sheafToPresheaf K (Type w)).map (u.map b)).app (op Y''))
            ((((sheafToPresheaf K (Type w)).map (u.map b2)).app (op Y'')) s'')
        simp only [t]
        rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp, hcomp,
          u.map_comp, Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [key1, hs'', NatTrans.naturality_apply, hse]
      rfl
    exact Sheaf.epi_of_isLocallySurjective _
  · haveI : Sheaf.IsLocallySurjective (Sigma.desc fun c : C => terminal.from (u.obj c)) := by
      constructor
      intro Y s
      obtain ⟨T, hT, h⟩ := hLocalTerm Y
      refine K.superset_covering ?_ hT
      intro Y' a ha
      obtain ⟨e, ⟨se⟩⟩ := h Y' a ha
      let t := (((sheafToPresheaf K (Type w)).map
        (Sigma.ι (fun c : C => u.obj c) (p.obj e))).app (op Y')) se
      refine ⟨t, ?_⟩
      haveI : Unique ((⊤_ Sheaf K (Type w)).obj.obj (op Y')) :=
        Types.isTerminalEquivUnique _
          (IsTerminal.isTerminalObj ((evaluation Dᵒᵖ (Type w)).obj (op Y'))
            (⊤_ Sheaf K (Type w)).obj
            (IsTerminal.isTerminalObj (sheafToPresheaf K (Type w))
              (⊤_ Sheaf K (Type w)) terminalIsTerminal))
      exact (Unique.eq_default _).trans (Unique.eq_default _).symm
    exact Sheaf.epi_of_isLocallySurjective _

end HodgeAtoms.Stack
