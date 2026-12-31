module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child2.affine_open.etale_prestack
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Pseudofunctor.LocallyDiscreteOpToCat
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent (invertibleSheafPseudofunctor etale_invertible_sheaf_isPrestackFor)

namespace HodgeAtoms

/-- Another descent of the same normalized chart lines is uniquely isomorphic to the
constructed line by an isomorphism compatible with the chart identifications. -/
@[blueprint "scheme_nodal_dualizing_line_unique"]
theorem schemeNodalDualizingLine_unique
    {B S C : Scheme.{u}}
    (sS : S ⟶ B) (sC : C ⟶ B)
    (f : C ⟶ S) (hf_comm : f ≫ sS = sC) [TauCeti.AlgebraicGeometry.PrestableFamily f]
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    let line (A : LCICurveChart f) :=
      letI := A.smooth
      localDeterminantLine A.p A.i A.d A.smooth A.positive A.regular A.conormalRank
    ∀ (φ : ∀ A : LCICurveChart f, (Scheme.Modules.pullback A.e).obj M.obj ≅ line A),
      (∀ (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e),
        (Scheme.Modules.pullback r).mapIso (φ A) ≪≫
          (local_orientation_comparison_exists f A B r hr).exists.choose =
          (Scheme.Modules.pullbackComp r A.e).app M.obj ≪≫
            (Scheme.Modules.pullbackCongr hr).app M.obj ≪≫ φ B) →
      ∃! e : schemeNodalDualizingLine sS sC f hf_comm ≅ M.obj,
        ∀ A : LCICurveChart f,
          (Scheme.Modules.pullback A.e).mapIso e ≪≫ φ A =
            schemeNodalDualizingLine_chartIso sS sC f hf_comm A := by
  intro line φ hφnat
  classical
  -- The constructed line and `M`, as objects of the invertible-sheaf pseudofunctor.
  let Linv : invertibleSheafPseudofunctor.{u}.obj (.mk (op C)) :=
    ⟨schemeNodalDualizingLine sS sC f hf_comm,
      schemeNodalDualizingLine_isInvertible sS sC f hf_comm⟩
  let Minv : invertibleSheafPseudofunctor.{u}.obj (.mk (op C)) := M
  -- The quotient local isomorphism over a chart: chart iso of the constructed line,
  -- followed by the inverse of the given trivialization of `M`.
  let eA : ∀ A : LCICurveChart f,
      (Scheme.Modules.pullback A.e).obj (schemeNodalDualizingLine sS sC f hf_comm) ≅
        (Scheme.Modules.pullback A.e).obj M.obj :=
    fun A => schemeNodalDualizingLine_chartIso sS sC f hf_comm A ≪≫ (φ A).symm
  have hLinv : Linv.obj = schemeNodalDualizingLine sS sC f hf_comm := rfl
  have hMinv : Minv.obj = M.obj := rfl
  -- The charts form an étale cover of `C`.
  have hCover : Sieve.ofArrows (fun A : LCICurveChart f => A.W) (fun A => A.e) ∈
      Scheme.etaleTopology C := by
    apply Precoverage.generate_mem_toGrothendieck
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    refine ⟨?_, fun A => A.etale⟩
    intro x
    obtain ⟨A, g, hg, y, hy⟩ := nodalChart_refinement_cover f (𝟙 C) x
    refine ⟨A, y, ?_⟩
    rw [← hg]
    simpa using hy
  -- The modules-level formula for `pullHom` in the invertible-sheaf pseudofunctor.
  have hpullHom_hom :
      ∀ {X₁ X₂ W₁ W₂ : Scheme.{u}}
        {N₁ : invertibleSheafPseudofunctor.obj (.mk (op X₁))}
        {N₂ : invertibleSheafPseudofunctor.obj (.mk (op X₂))}
        {f₁ : W₁ ⟶ X₁} {f₂ : W₁ ⟶ X₂}
        (ψ : (invertibleSheafPseudofunctor.map f₁.op.toLoc).toFunctor.obj N₁ ⟶
          (invertibleSheafPseudofunctor.map f₂.op.toLoc).toFunctor.obj N₂)
        (c : W₂ ⟶ W₁) (gf₁ : W₂ ⟶ X₁) (gf₂ : W₂ ⟶ X₂)
        (h₁ : c ≫ f₁ = gf₁) (h₂ : c ≫ f₂ = gf₂),
        (pullHom ψ c gf₁ gf₂ h₁ h₂).hom =
          ((Scheme.Modules.pullbackComp c f₁).app N₁.obj ≪≫
            (Scheme.Modules.pullbackCongr h₁).app N₁.obj).inv ≫
          (Scheme.Modules.pullback c).map ψ.hom ≫
          ((Scheme.Modules.pullbackComp c f₂).app N₂.obj ≪≫
            (Scheme.Modules.pullbackCongr h₂).app N₂.obj).hom := by
    intro X₁ X₂ W₁ W₂ N₁ N₂ f₁ f₂ ψ c gf₁ gf₂ h₁ h₂
    subst h₁ h₂
    dsimp [pullHom, Pseudofunctor.mapComp', invertibleSheafPseudofunctor]
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl]
    rfl
  -- Quotient compatibility under a chart refinement, at modules level.
  have hquot : ∀ (A B : LCICurveChart f) (r : B.W ⟶ A.W) [Etale r] (hr : r ≫ A.e = B.e),
      (Scheme.Modules.pullback r).map (eA A).hom ≫
          ((Scheme.Modules.pullbackComp r A.e).app M.obj ≪≫
            (Scheme.Modules.pullbackCongr hr).app M.obj).hom =
        ((Scheme.Modules.pullbackComp r A.e).app
            (schemeNodalDualizingLine sS sC f hf_comm) ≪≫
          (Scheme.Modules.pullbackCongr hr).app
            (schemeNodalDualizingLine sS sC f hf_comm)).hom ≫ (eA B).hom := by
    intro A B r _ hr
    have hψ := schemeNodalDualizingLine_chartIso_natural sS sC f hf_comm A B r hr
    have hφ := hφnat A B r hr
    have hψh := congrArg Iso.hom hψ
    have hφh := congrArg Iso.hom hφ
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at hψh hφh
    -- Cancel the common normalized comparison against `φ`.
    have hkey : (Scheme.Modules.pullback r).map (φ A).inv ≫
        ((Scheme.Modules.pullbackComp r A.e).app M.obj ≪≫
          (Scheme.Modules.pullbackCongr hr).app M.obj).hom =
        (local_orientation_comparison_exists f A B r hr).exists.choose.hom ≫ (φ B).inv := by
      apply (cancel_epi ((Scheme.Modules.pullback r).map (φ A).hom)).1
      calc (Scheme.Modules.pullback r).map (φ A).hom ≫
            ((Scheme.Modules.pullback r).map (φ A).inv ≫
              ((Scheme.Modules.pullbackComp r A.e).app M.obj ≪≫
                (Scheme.Modules.pullbackCongr hr).app M.obj).hom) =
          ((Scheme.Modules.pullbackComp r A.e).app M.obj ≪≫
            (Scheme.Modules.pullbackCongr hr).app M.obj).hom := by
            rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
            simp only [CategoryTheory.Functor.map_id, Category.id_comp]
        _ = (Scheme.Modules.pullback r).map (φ A).hom ≫
            ((local_orientation_comparison_exists f A B r hr).exists.choose.hom ≫
              (φ B).inv) := by
            rw [← Category.assoc, hφh]
            simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, Iso.hom_inv_id,
              Category.comp_id]
    have heA : (eA A).hom =
        (schemeNodalDualizingLine_chartIso sS sC f hf_comm A).hom ≫ (φ A).inv := rfl
    have heB : (eA B).hom =
        (schemeNodalDualizingLine_chartIso sS sC f hf_comm B).hom ≫ (φ B).inv := rfl
    rw [heA, heB, Functor.map_comp, Category.assoc, hkey, ← Category.assoc, hψh]
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  -- The quotient local isomorphisms in the invertible-sheaf pseudofunctor.
  let sAiso : ∀ A : LCICurveChart f,
      (invertibleSheafPseudofunctor.map A.e.op.toLoc).toFunctor.obj Linv ≅
        (invertibleSheafPseudofunctor.map A.e.op.toLoc).toFunctor.obj Minv :=
    fun A => ObjectProperty.isoMk
      (P := TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.W) (eA A)
  let sA : ∀ A : LCICurveChart f,
      (invertibleSheafPseudofunctor.map A.e.op.toLoc).toFunctor.obj Linv ⟶
        (invertibleSheafPseudofunctor.map A.e.op.toLoc).toFunctor.obj Minv :=
    fun A => (sAiso A).hom
  have hsA : ∀ A : LCICurveChart f, (sA A).hom = (eA A).hom := fun A => rfl
  -- Pulling a quotient local isomorphism back along a chart refinement gives the
  -- quotient local isomorphism of the refinement.
  have hrefine : ∀ (B E : LCICurveChart f) (r : E.W ⟶ B.W) [Etale r]
      (hr : r ≫ B.e = E.e)
      (sB : (invertibleSheafPseudofunctor.map B.e.op.toLoc).toFunctor.obj Linv ⟶
        (invertibleSheafPseudofunctor.map B.e.op.toLoc).toFunctor.obj Minv)
      (hsB : sB.hom = (eA B).hom),
      pullHom sB r E.e E.e hr hr = sA E := by
    intro B E r _ hr sB hsB
    apply ObjectProperty.hom_ext
    rw [hpullHom_hom sB r E.e E.e hr hr, hsB, hsA E]
    show ((Scheme.Modules.pullbackComp r B.e).app
          (schemeNodalDualizingLine sS sC f hf_comm) ≪≫
        (Scheme.Modules.pullbackCongr hr).app
          (schemeNodalDualizingLine sS sC f hf_comm)).inv ≫
        (Scheme.Modules.pullback r).map (eA B).hom ≫
        ((Scheme.Modules.pullbackComp r B.e).app M.obj ≪≫
          (Scheme.Modules.pullbackCongr hr).app M.obj).hom = (eA E).hom
    rw [hquot B E r hr]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- Compatibility of quotient local isomorphisms over any common scheme: reduce to
  -- the universal pullback of the two chart maps, then to a chart refinement of it.
  have hcommon : ∀ (A B : LCICurveChart f)
      (sA' : (invertibleSheafPseudofunctor.map A.e.op.toLoc).toFunctor.obj Linv ⟶
        (invertibleSheafPseudofunctor.map A.e.op.toLoc).toFunctor.obj Minv)
      (hsA' : sA'.hom = (eA A).hom)
      (sB' : (invertibleSheafPseudofunctor.map B.e.op.toLoc).toFunctor.obj Linv ⟶
        (invertibleSheafPseudofunctor.map B.e.op.toLoc).toFunctor.obj Minv)
      (hsB' : sB'.hom = (eA B).hom)
      {Z : Scheme.{u}} (hA : Z ⟶ A.W) (hB : Z ⟶ B.W) (hZ : hA ≫ A.e = hB ≫ B.e),
      pullHom sA' hA (hA ≫ A.e) (hA ≫ A.e) rfl rfl =
        pullHom sB' hB (hA ≫ A.e) (hA ≫ A.e) hZ.symm hZ.symm := by
    intro A B sA' hsA' sB' hsB' Z hA hB hZ
    let Y : Scheme.{u} := pullback A.e B.e
    let pA : Y ⟶ A.W := pullback.fst A.e B.e
    let pB : Y ⟶ B.W := pullback.snd A.e B.e
    have hY : pullHom sA' pA (pA ≫ A.e) (pA ≫ A.e) rfl rfl =
        pullHom sB' pB (pA ≫ A.e) (pA ≫ A.e)
          pullback.condition.symm pullback.condition.symm := by
      haveI : Etale pA := MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback A.e B.e).flip B.etale
      haveI : Etale A.e := A.etale
      haveI : Etale (pA ≫ A.e) := inferInstance
      have hcovY : ∀ y : Y, ∃ (E : LCICurveChart f) (gm : E.W ⟶ Y),
          gm ≫ (pA ≫ A.e) = E.e ∧ y ∈ Set.range gm := fun y =>
        nodalChart_refinement_cover f (pA ≫ A.e) y
      choose E gm hgm hy using hcovY
      have hCoverY : Sieve.ofArrows (fun y => (E y).W) gm ∈ Scheme.etaleTopology Y := by
        apply Precoverage.generate_mem_toGrothendieck
        apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
        refine ⟨?_, fun y => ?_⟩
        · intro y'
          exact ⟨y', hy y'⟩
        · haveI : Etale (gm y ≫ (pA ≫ A.e)) := by
            rw [hgm y]; exact (E y).etale
          exact Etale.of_comp (gm y) (pA ≫ A.e)
      have hPreY : invertibleSheafPseudofunctor.IsPrestackFor
          (Presieve.ofArrows (fun y => (E y).W) gm) :=
        etale_invertible_sheaf_isPrestackFor gm hCoverY
      apply Pseudofunctor.IsPrestackFor.hom_ext hPreY
      intro T r hr
      obtain ⟨y⟩ := hr
      have hrA : (gm y ≫ pA) ≫ A.e = (E y).e := by rw [Category.assoc, hgm y]
      have hrB : (gm y ≫ pB) ≫ B.e = (E y).e := by
        rw [Category.assoc, ← pullback.condition, hgm y]
      haveI : Etale (gm y ≫ pA) := by
        haveI : Etale ((gm y ≫ pA) ≫ A.e) := by rw [hrA]; exact (E y).etale
        exact Etale.of_comp (gm y ≫ pA) A.e
      haveI : Etale B.e := B.etale
      haveI : Etale (gm y ≫ pB) := by
        haveI : Etale ((gm y ≫ pB) ≫ B.e) := by rw [hrB]; exact (E y).etale
        exact Etale.of_comp (gm y ≫ pB) B.e
      have hEqA : pullHom sA' (gm y ≫ pA) (E y).e (E y).e hrA hrA = sA (E y) :=
        hrefine A (E y) (gm y ≫ pA) hrA sA' hsA'
      have hEqB : pullHom sB' (gm y ≫ pB) (E y).e (E y).e hrB hrB = sA (E y) :=
        hrefine B (E y) (gm y ≫ pB) hrB sB' hsB'
      have hL : pullHom (pullHom sA' pA (pA ≫ A.e) (pA ≫ A.e) rfl rfl) (gm y)
          (E y).e (E y).e (hgm y) (hgm y) =
          pullHom sA' (gm y ≫ pA) (E y).e (E y).e hrA hrA := by
        rw [pullHom_pullHom]
      have hR : pullHom (pullHom sB' pB (pA ≫ A.e) (pA ≫ A.e)
            pullback.condition.symm pullback.condition.symm) (gm y)
          (E y).e (E y).e (hgm y) (hgm y) =
          pullHom sB' (gm y ≫ pB) (E y).e (E y).e hrB hrB := by
        rw [pullHom_pullHom]
      rw [map_eq_pullHom _ (gm y) (E y).e (E y).e (hgm y) (hgm y),
        map_eq_pullHom _ (gm y) (E y).e (E y).e (hgm y) (hgm y), hL, hR, hEqA, hEqB]
    let u : Z ⟶ Y := pullback.lift hA hB hZ
    have huA : u ≫ pA = hA := pullback.lift_fst hA hB hZ
    have huB : u ≫ pB = hB := pullback.lift_snd hA hB hZ
    have hu_e : u ≫ (pA ≫ A.e) = hA ≫ A.e := by rw [← Category.assoc, huA]
    have hpull_congr :
        ∀ {W : Scheme.{u}} {f₁ : W ⟶ C}
          (s : (invertibleSheafPseudofunctor.map f₁.op.toLoc).toFunctor.obj Linv ⟶
            (invertibleSheafPseudofunctor.map f₁.op.toLoc).toFunctor.obj Minv)
          {a b : Z ⟶ W} (hab : a = b) (g₀ : Z ⟶ C)
          (ha : a ≫ f₁ = g₀) (hb : b ≫ f₁ = g₀),
          pullHom s a g₀ g₀ ha ha = pullHom s b g₀ g₀ hb hb := by
      intro W f₁ s a b hab g₀ ha hb
      subst hab
      rfl
    have h1 : pullHom (pullHom sA' pA (pA ≫ A.e) (pA ≫ A.e) rfl rfl) u
        (hA ≫ A.e) (hA ≫ A.e) hu_e hu_e =
        pullHom sA' hA (hA ≫ A.e) (hA ≫ A.e) rfl rfl := by
      rw [pullHom_pullHom]
      exact hpull_congr sA' huA (hA ≫ A.e) _ _
    have h2 : pullHom (pullHom sB' pB (pA ≫ A.e) (pA ≫ A.e)
          pullback.condition.symm pullback.condition.symm) u
          (hA ≫ A.e) (hA ≫ A.e) hu_e hu_e =
        pullHom sB' hB (hA ≫ A.e) (hA ≫ A.e) hZ.symm hZ.symm := by
      rw [pullHom_pullHom]
      exact hpull_congr sB' huB (hA ≫ A.e) _ _
    exact h1.symm.trans ((congrArg
      (fun ψ => pullHom ψ u (hA ≫ A.e) (hA ≫ A.e) hu_e hu_e) hY).trans h2)
  -- Glue the quotient local isomorphisms to a global morphism by étale descent
  -- for morphisms of invertible sheaves.
  haveI : invertibleSheafPseudofunctor.IsPrestack Scheme.etaleTopology :=
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.etale_invertible_sheaf_effective_descent.child2.affine_open.invertibleSheafPseudofunctor_isPrestack_etale
  let R : Sieve C := Sieve.ofArrows (fun A : LCICurveChart f => A.W) (fun A => A.e)
  have hex : ∀ {T : Scheme.{u}} (g : T ⟶ C), R g →
      ∃ (A : LCICurveChart f) (h : T ⟶ A.W), g = h ≫ A.e :=
    fun {T} g hg => (Sieve.mem_ofArrows_iff _ _ g).mp hg
  let Aof : ∀ {T : Scheme.{u}} (g : T ⟶ C), R g → LCICurveChart f :=
    fun {T} g hg => Classical.choose (hex g hg)
  let hof : ∀ {T : Scheme.{u}} (g : T ⟶ C) (hg : R g), T ⟶ (Aof g hg).W :=
    fun {T} g hg => Classical.choose (Classical.choose_spec (hex g hg))
  let heof : ∀ {T : Scheme.{u}} (g : T ⟶ C) (hg : R g), g = hof g hg ≫ (Aof g hg).e :=
    fun {T} g hg => Classical.choose_spec (Classical.choose_spec (hex g hg))
  let s : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ C) (hg : R g),
      (invertibleSheafPseudofunctor.map g.op.toLoc).toFunctor.obj Linv ⟶
        (invertibleSheafPseudofunctor.map g.op.toLoc).toFunctor.obj Minv :=
    fun ⦃T⦄ g hg =>
      pullHom (sA (Aof g hg)) (hof g hg) g g (heof g hg).symm (heof g hg).symm
  have hs : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ C) (hg : R g) ⦃T' : Scheme.{u}⦄
      (h : T' ⟶ T) (g' : T' ⟶ C) (hg' : R g') (e : h ≫ g = g'),
      pullHom (s g hg) h g' g' e e = s g' hg' := by
    intro T g hg T' h g' hg' e
    have eq1 : (h ≫ hof g hg) ≫ (Aof g hg).e = g' := by
      rw [Category.assoc, ← heof g hg, e]
    have hZ : (h ≫ hof g hg) ≫ (Aof g hg).e = hof g' hg' ≫ (Aof g' hg').e :=
      eq1.trans (heof g' hg')
    have step1 : pullHom (s g hg) h g' g' e e =
        pullHom (sA (Aof g hg)) (h ≫ hof g hg) g' g' eq1 eq1 := by
      show pullHom (pullHom (sA (Aof g hg)) (hof g hg) g g
        (heof g hg).symm (heof g hg).symm) h g' g' e e = _
      rw [pullHom_pullHom]
    have step2 : s g' hg' = pullHom (sA (Aof g' hg')) (hof g' hg') g' g'
        (heof g' hg').symm (heof g' hg').symm := rfl
    rw [step1, step2]
    subst eq1
    exact hcommon (Aof g hg) (Aof ((h ≫ hof g hg) ≫ (Aof g hg).e) hg')
      (sA (Aof g hg)) (hsA _)
      (sA (Aof ((h ≫ hof g hg) ≫ (Aof g hg).e) hg')) (hsA _)
      (h ≫ hof g hg) (hof ((h ≫ hof g hg) ≫ (Aof g hg).e) hg') hZ
  obtain ⟨φglob, hφglob⟩ := Pseudofunctor.IsPrestack.exists_map_eq
    (F := invertibleSheafPseudofunctor) hCover s hs
  haveI : ∀ A : LCICurveChart f, IsIso (sA A) := fun A => Iso.isIso_hom (sAiso A)
  haveI : IsIso φglob := by
    apply Pseudofunctor.IsPrestack.isIso_of_isIso_map hCover φglob
    intro Z g hg
    rw [hφglob g hg]
    show IsIso (pullHom (sA (Aof g hg)) (hof g hg) g g (heof g hg).symm (heof g hg).symm)
    infer_instance
  let e : schemeNodalDualizingLine sS sC f hf_comm ≅ M.obj :=
    { hom := φglob.hom
      inv := (inv φglob).hom
      hom_inv_id := congrArg (fun ψ : Linv ⟶ Linv => ψ.hom) (IsIso.hom_inv_id φglob)
      inv_hom_id := congrArg (fun ψ : Minv ⟶ Minv => ψ.hom) (IsIso.inv_hom_id φglob) }
  have hpullA : ∀ A : LCICurveChart f,
      (Scheme.Modules.pullback A.e).map φglob.hom = (eA A).hom := by
    intro A
    have hgA : R A.e := Sieve.ofArrows_mk _ _ A
    have h1 := hφglob A.e hgA
    have h2 : ((invertibleSheafPseudofunctor.map A.e.op.toLoc).toFunctor.map φglob).hom =
        (pullHom (sA (Aof A.e hgA)) (hof A.e hgA) A.e A.e
          (heof A.e hgA).symm (heof A.e hgA).symm).hom :=
      congrArg (fun ψ => ψ.hom) h1
    have h3 : pullHom (sA A) (𝟙 A.W) A.e A.e (Category.id_comp _) (Category.id_comp _) =
        pullHom (sA (Aof A.e hgA)) (hof A.e hgA) A.e A.e
          (heof A.e hgA).symm (heof A.e hgA).symm :=
      hcommon A (Aof A.e hgA) (sA A) (hsA A) (sA (Aof A.e hgA)) (hsA _)
        (𝟙 A.W) (hof A.e hgA) (by rw [Category.id_comp]; exact heof A.e hgA)
    rw [pullHom_id] at h3
    exact h2.trans ((congrArg (fun ψ => ψ.hom) h3.symm).trans (hsA A))
  refine ⟨e, ?_, ?_⟩
  · intro A
    apply Iso.ext
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    have hehom : e.hom = φglob.hom := rfl
    have heAeq : (eA A).hom =
        (schemeNodalDualizingLine_chartIso sS sC f hf_comm A).hom ≫ (φ A).inv := rfl
    rw [hehom, hpullA A, heAeq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro e' he'
    let φ' : Linv ⟶ Minv := ObjectProperty.homMk e'.hom
    have hpre : invertibleSheafPseudofunctor.IsPrestackFor
        (Presieve.ofArrows (fun A : LCICurveChart f => A.W) (fun A => A.e)) :=
      etale_invertible_sheaf_isPrestackFor _ hCover
    have hEq : φ' = φglob := by
      apply Pseudofunctor.IsPrestackFor.hom_ext hpre
      intro Z r hr
      obtain ⟨A⟩ := hr
      apply ObjectProperty.hom_ext
      show (Scheme.Modules.pullback A.e).map e'.hom =
        (Scheme.Modules.pullback A.e).map φglob.hom
      rw [hpullA A]
      have hchart := congrArg Iso.hom (he' A)
      simp only [Iso.trans_hom, Functor.mapIso_hom] at hchart
      have heAeq : (eA A).hom =
          (schemeNodalDualizingLine_chartIso sS sC f hf_comm A).hom ≫ (φ A).inv := rfl
      rw [heAeq]
      apply (cancel_mono (φ A).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hchart
    apply Iso.ext
    exact congrArg (fun ψ : Linv ⟶ Minv => ψ.hom) hEq

end HodgeAtoms
