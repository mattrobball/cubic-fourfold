module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_basis
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
local notation "sp(" l ")" => Spec.map (CommRingCat.ofHom l)
open Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans TensorProduct
attribute [local instance] BigJFixedMarkedChart.alg BigJFixedMarkedChart.hk
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "cm(" x ")" => CoGrothendieck.map x

/-- The mixed tensor of the two marking vectors on glued families
changes by the smoothing multiplier on a common affine refinement. -/
theorem bigJFixed_marked_tensor {m n k : ℕ}
    {i : Fin m} {j : Fin n} {e : OneNodeMarks i j ≃ Fin k}
    {D : SchPseudofunctor.{0}} {X : D ⟶ markedCurveStack m}
    {Y : D ⟶ markedCurveStack n} {Z : D ⟶ markedCurveStack k}
    (H : OneNodeCurveCutGluing i j e X Y Z)
    {U P : StackOver Ground} {π : StackOver.Hom U P}
    {A : GWSmoothingAmbient π} {Q : StackInGroupoids.{0}} {r : StackInGroupoids.Hom Q A.nodes.X}
    {R R₁ R₂ B : CommRingCat.{0}} [Algebra R B]
    {t₁ : StackInGroupoids.Hom (schemeStack (Spec R₁)) Q}
    {t₂ : StackInGroupoids.Hom (schemeStack (Spec R₂)) Q}
    (W : BigJFixedMarkedChart A r t₁) (V : BigJFixedMarkedChart A r t₂)
    (f : Spec R ⟶ Spec R₁) (g : Spec R ⟶ Spec R₂) [Etale f]
    (l : W.B →+* B) (m' : V.B →+* B) [Etale sp(l)] (σ : B →ₐ[R] R)
    (hs : sp(σ.toRingHom) ≫ sp(l) = f ≫ sp(W.σ.toRingHom))
    (hr : sp(σ.toRingHom) ≫ sp(m') = g ≫ sp(V.σ.toRingHom))
    (a b c d : B) (hu : m' V.x = a*l W.x + b*l W.y)
    (hv : m' V.y = c*l W.x + d*l W.y) (hac : σ (a*c) = 0) (hbd : σ (b*d) = 0)
    {x : D.obj ⟨op (Spec R)⟩} {y : D.obj ⟨op (Spec R₁)⟩} {z : D.obj ⟨op (Spec R₂)⟩}
    (t : CoGrothendieck.mk (F := D) (Spec R) x ⟶ ⟨Spec R₁,y⟩)
    (u : CoGrothendieck.mk (F := D) (Spec R) x ⟶ ⟨Spec R₂,z⟩)
    (ht : t.base = f) (hu' : u.base = g)
    {hG : IsGroupoidValued (markedCurveStack.{0} m)}
    {hS : (markedCurveStack.{0} m).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS' : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack m,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation j hG' hS' M₀) :
    let obj {S : CommRingCat.{0}} (v : D.obj ⟨op (Spec S)⟩) : D.CoGrothendieck := ⟨Spec S,v⟩
    let L {S : CommRingCat.{0}} (v : D.obj ⟨op (Spec S)⟩) :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso S).inv.hom).obj
        (L₀.carrier.val.obj (op (cm(X).obj (obj v))))
    let M {S : CommRingCat.{0}} (v : D.obj ⟨op (Spec S)⟩) :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso S).inv.hom).obj
        (M₀.carrier.val.obj (op (cm(Y).obj (obj v))))
    let C {S : CommRingCat.{0}} (v : D.obj ⟨op (Spec S)⟩) :=
      (familyOf (cm(Z).obj (obj v)).fiber).space
    let left := (bigJFixed_marked_vector i hG hS L₀ hL).choose
    let right := (bigJFixed_marked_vector j hG' hS' M₀ hM).choose
    letI {S : CommRingCat.{0}} (N : ModuleCat.{0} S) : Module (MulOpposite S) N :=
      Module.compHom N (RingEquiv.toOpposite S).symm.toRingHom
    letI {S : CommRingCat.{0}} (N : ModuleCat.{0} S) : IsCentralScalar S N := ⟨fun _ _ => rfl⟩
    ∀ (G : yoneda.obj (Spec B) ⟶ (C x).left.obj)
      (_hp : G ≫ (C x).hom.hom = yoneda.map (Spec.algebraMap R B))
      (F₁ : yoneda.obj W.D ≅ (C y).left.obj) (F₂ : yoneda.obj V.D ≅ (C z).left.obj)
      (_hl : yoneda.map sp(l) ≫ yoneda.map W.k ≫ F₁.hom = G ≫ markedCurveTotalMap (cm(Z).map t))
      (_hm : yoneda.map (sp(m') ≫ V.k) ≫ F₂.hom = G ≫ markedCurveTotalMap (cm(Z).map u))
      (ρ : W.B →+* TrivSqZeroExt R₁ (L y)) (τ : W.B →+* TrivSqZeroExt R₁ (M y))
      (ρ' : V.B →+* TrivSqZeroExt R₂ (L z)) (τ' : V.B →+* TrivSqZeroExt R₂ (M z))
      (_ha : ∀ w, (ρ w).fst = W.σ w) (_hb : ∀ w, (τ w).fst = W.σ w)
      (_ha' : ∀ w, (ρ' w).fst = V.σ w) (_hb' : ∀ w, (τ' w).fst = V.σ w)
      (_qa : (yoneda.map W.k ≫ F₁.hom).app _ sp(ρ) =
        (H.glue (obj y)).left.left.hom.app _ (left R₁ (cm(X).obj (obj y)).fiber).val)
      (_qb : (yoneda.map W.k ≫ F₁.hom).app _ sp(τ) =
        (H.glue (obj y)).right.left.hom.app _ (right R₁ (cm(Y).obj (obj y)).fiber).val)
      (_qa' : (yoneda.map V.k ≫ F₂.hom).app _ sp(ρ') =
        (H.glue (obj z)).left.left.hom.app _ (left R₂ (cm(X).obj (obj z)).fiber).val)
      (_qb' : (yoneda.map V.k ≫ F₂.hom).app _ sp(τ') =
        (H.glue (obj z)).right.left.hom.app _ (right R₂ (cm(Y).obj (obj z)).fiber).val),
      let p := fun w => id (α := ↥(L x)) (L₀.carrier.val.map (cm(X).map t).op (ρ w).snd)
      let q := fun w => id (α := ↥(M x)) (M₀.carrier.val.map (cm(Y).map t).op (τ w).snd)
      let p' := fun w => id (α := ↥(L x)) (L₀.carrier.val.map (cm(X).map u).op (ρ' w).snd)
      let q' := fun w => id (α := ↥(M x)) (M₀.carrier.val.map (cm(Y).map u).op (τ' w).snd)
      p' V.x ⊗ₜ[R] q' V.y + p' V.y ⊗ₜ[R] q' V.x =
        σ (a*d+b*c) • (p W.x ⊗ₜ[R] q W.y + p W.y ⊗ₜ[R] q W.x) := by
  intro obj L M C left right
  let {S : CommRingCat.{0}} (N : ModuleCat.{0} S) : Module (MulOpposite S) N :=
    Module.compHom N (RingEquiv.toOpposite S).symm.toRingHom
  let {S : CommRingCat.{0}} (N : ModuleCat.{0} S) : IsCentralScalar S N := ⟨fun _ _ => rfl⟩
  intro G hp F₁ F₂ hl hm ρ τ ρ' τ' ha hb ha' hb' qa qb qa' qb'
  have hP := (markedCurveTotalMap_cartesian (cm(Z).map t)).1
  have ht' : (cm(Z).map t).base = f := ht
  rw [ht'] at hP
  obtain ⟨p,hp',p₁,p₂⟩ := bigJFixed_marked_pair i hG hS L₀ hL
    (cm(X).obj (obj x)).fiber (cm(X).obj (obj y)).fiber (cm(X).obj (obj z)).fiber
    f g (cm(X).map t) (cm(X).map u) ht hu' l m' σ W.σ.toRingHom V.σ.toRingHom hs hr
    G _ hp _ _ _ hP _ _ _ (congrArg InducedCategory.Hom.hom (Over.w (H.glue (obj x)).left))
    (H.left_comm t) (H.left_comm u) V.k _ F₂ hl hm ρ ρ' ha ha' qa qa'
  obtain ⟨q,hq',q₁,q₂⟩ := bigJFixed_marked_pair j hG' hS' M₀ hM
    (cm(Y).obj (obj x)).fiber (cm(Y).obj (obj y)).fiber (cm(Y).obj (obj z)).fiber
    f g (cm(Y).map t) (cm(Y).map u) ht hu' l m' σ W.σ.toRingHom V.σ.toRingHom hs hr
    G _ hp _ _ _ hP _ _ _ (congrArg InducedCategory.Hom.hom (Over.w (H.glue (obj x)).right))
    (H.right_comm t) (H.right_comm u) V.k _ F₂ hl hm τ τ' hb hb' qb qb'
  have hz (w : W.B) (hw : W.σ w = 0) : σ (l w) = 0 := by
    obtain ⟨φ,hφ⟩ := Spec.map_surjective f
    rw [← hφ,← Spec.map_comp,← Spec.map_comp] at hs
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hs)) w).trans
      (show φ (W.σ w) = 0 by rw [hw,map_zero])
  have HH := bigJFixed_branchChange p q σ.toRingHom hp' hq' (l W.x) (l W.y)
    a b c d (hz _ W.hx) (hz _ W.hy) hac hbd
  rw [← hu,← hv,p₁,p₁,q₁,q₁,p₂,p₂,q₂,q₂] at HH
  exact HH
end HodgeAtoms.Stack
