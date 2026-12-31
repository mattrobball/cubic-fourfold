module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_invertible
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti TensorProduct
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
open TauCeti.AlgebraicGeometry MarkedCurveSections
attribute [local instance] BigJFixedMarkedChart.alg BigJFixedMarkedChart.hk
local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- The two representing modules admit a mixed basis computed by
the universal marking lifts on a normalized chart. -/
theorem bigJFixed_marked_basis {R : CommRingCat.{0}} {m n k : ℕ}
    {i : Fin m} {j : Fin n} {e : OneNodeMarks i j ≃ Fin k}
    {X : Family m (Spec R)} {Y : Family n (Spec R)} {Z : MarkedCurveFamily (Spec R) k}
    (G : OneNodeCurveGlued i j e (familyOf X) (familyOf Y) Z)
    {U P : StackOver Ground} {π : StackOver.Hom U P}
    {A : GWSmoothingAmbient π} {Q : StackInGroupoids.{0}} {r : StackInGroupoids.Hom Q A.nodes.X}
    {t : StackInGroupoids.Hom (schemeStack (Spec R)) Q}
    (W : BigJFixedMarkedChart A r t)
    (F : yoneda.obj W.D ≅ Z.space.left.obj)
    (hF : F.hom ≫ Z.space.hom.hom = yoneda.map W.s)
    (hσ : yoneda.map (Spec.map (CommRingCat.ofHom W.σ.toRingHom) ≫ W.k) ≫ F.hom =
      ((familyOf X).marking i).hom ≫ G.left.left.hom)
    {hG : IsGroupoidValued (markedCurveStack.{0} m)}
    {hS : (markedCurveStack.{0} m).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS' : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack m,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation j hG' hS' M₀) :
    let L := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ⟨Spec R,X⟩))
    let M := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ⟨Spec R,Y⟩))
    ∀ (u : markedCurveInfinitesimalLifts (familyOf X) i L)
      (v : markedCurveInfinitesimalLifts (familyOf Y) j M),
    letI (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    ∀ (_hu : ∀ N : ModuleCat.{0} R, Function.Injective (fun φ : L ⟶ N =>
      (familyOf X).space.left.obj.map (Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.map φ.hom).toRingHom)).op u.val))
    (_hv : ∀ N : ModuleCat.{0} R, Function.Injective (fun φ : M ⟶ N =>
      (familyOf Y).space.left.obj.map (Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.map φ.hom).toRingHom)).op v.val)),
    ∃ (ρ : W.B →+* TrivSqZeroExt R L) (τ : W.B →+* TrivSqZeroExt R M),
      (∀ z, (ρ z).fst = W.σ z) ∧ (∀ z, (τ z).fst = W.σ z) ∧
      (yoneda.map W.k ≫ F.hom).app _ (Spec.map (CommRingCat.ofHom ρ)) = G.left.left.hom.app _ u.val ∧
      (yoneda.map W.k ≫ F.hom).app _ (Spec.map (CommRingCat.ofHom τ)) = G.right.left.hom.app _ v.val ∧
      ∃ E : R ≃ₗ[R] (L ⊗[R] M),
        E 1 = (ρ W.x).snd ⊗ₜ[R] (τ W.y).snd + (ρ W.y).snd ⊗ₜ[R] (τ W.x).snd := by
  intro L M u v
  let (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  have : Module.Invertible R L := bigJFixed_line_invertible i hG hS L₀ hL R X
  have : Module.Invertible R M := bigJFixed_line_invertible j hG' hS' M₀ hM R Y
  exact bigJFixed_chart_basis G W.s F hF W.k W.hks W.σ.toRingHom hσ
    W.x W.y W.hxy W.hx W.hy W.hj L M u v
end HodgeAtoms
