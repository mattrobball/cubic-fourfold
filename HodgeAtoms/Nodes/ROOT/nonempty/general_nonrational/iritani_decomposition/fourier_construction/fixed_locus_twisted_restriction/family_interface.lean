module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stable_interface
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_chart
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj
open TauCeti TauCeti.NodeAlgebra IsLocalRing
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- On an affine base, an attaching point with moving and stationary
branches persists over an étale neighbourhood after étale base change.
The node chart is obtained from prestability. -/
theorem bigJFixed_family_interface (Y : Over S) [IsSeparated Y.hom] [ModObj (T).X Y]
    {n : ℕ} (ξ : MarkedMapObject Y.hom (𝟙 S) n) (hs : ξ.of.obj.IsStableMap)
    (Q : Over S) [IsIntegral Q.left] [Smooth Q.hom]
    [IsSeparated Q.hom]
    (j : Q.left ⟶ ξ.of.obj.curve.total) [Mono j] (hj : j ≫ ξ.of.obj.curve.toBase = Q.hom)
    (f : Q ⟶ Y) (hf : j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left)
    (B : Over S) [IsIntegral B.left] [Nontrivial B.left] [Smooth B.hom] [IsSeparated B.hom]
    (t : S ⟶ B.left) (ht : t ≫ B.hom = 𝟙 _)
    (hm : f ∉ (fixedPointFunctor (T).X Y).obj (op Q)) :
    let A := TargetPresheafAction.ofModObj T Y
    ∃ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g ∧
    ∀ φ : ξ.of.obj.curve ≅ ξ.of.obj.curve,
      φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) g).hom →
    ∀ e : Q.left ⟶ Q.left, e ≫ j = j ≫ φ.hom.hom →
    ∀ s : S ⟶ Q.left, s ≫ Q.hom = 𝟙 _ → s ≫ e = s →
    ∀ {R : Type} [CommRing R] (base : Spec (.of R) ⟶ S) (r : S ⟶ Spec (.of R)),
    r ≫ base = 𝟙 _ →
    ∀ {X : Scheme.{0}} (π : X ⟶ Spec (.of R)) [PrestableFamily π]
      (b : Q.left ⟶ X) [Mono b] (k : B.left ⟶ X) [Mono k],
    b ≫ π = Q.hom ≫ r → k ≫ π = B.hom ≫ r →
    ∀ σ : X ≅ X, σ.hom ≫ π = π → e ≫ b = b ≫ σ.hom → k ≫ σ.hom = k →
    s ≫ b = t ≫ k → (s ≫ b) (closedPoint ℂ) ∉ π.smoothLocus →
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra R L) (_ : Algebra.Etale R L)
      (C : Scheme.{0}) (_ : C.Over (Spec (.of L))) (_ : PrestableFamily (C ↘ Spec (.of L)))
      (p : C ⟶ X), IsPullback p (C ↘ Spec (.of L)) π (Spec.algebraMap R L) ∧
      ∃ (D : Scheme.{0}) (d : D ⟶ (C.singularLocus L).subscheme),
        Etale (d ≫ (C.singularLocus L).subschemeι ≫ (C ↘ Spec (.of L))) ∧
        (s ≫ b) (closedPoint ℂ) ∈ Set.range (d ≫ (C.singularLocus L).subschemeι ≫ p) := by
  intro A
  obtain ⟨l,hl,test⟩ := bigJFixed_stable_interface Y ξ hs Q j hj f hf B t ht hm
  refine ⟨l,hl,?_⟩
  intro φ lift e he s hq se R _ base r split X π hπ b _ k _ hb hk σ hσ eb ks meet sing
  let : X.Over (Spec (.of R)) := ⟨π⟩
  obtain ⟨L,_,_,et,W,a,g,ψ,w,ρ,hg,hψ,wx,baseEq,wr,ha,origin⟩ :=
    bigJFixed_node_chart (R := R) X hπ.atWorstNodalOfRelativeDimensionOne (s ≫ b) sing
  let m := Spec.algebraMap R L
  let z := Spec.map (CommRingCat.ofHom ρ)
  let τ := ψ ≫ Spec.algebraMap L (NodeAlgebra L a)
  have eq : g ≫ π = τ ≫ m := baseEq.trans (Category.assoc _ _ _).symm
  have wz : w ≫ τ = z := wr
  have zr : z ≫ m = r := by
    rw [← wz,Category.assoc,← eq,← Category.assoc,wx,Category.assoc,hb,← Category.assoc,hq,Category.id_comp]
  let C := pullback π m
  let p := pullback.fst π m
  let q := pullback.snd π m
  let : C.Over (Spec (.of L)) := ⟨q⟩
  let : W.Over (Spec (.of L)) := ⟨τ⟩
  have pb : IsPullback p q π m := IsPullback.of_hasPullback π m
  have hq' : PrestableFamily q := MorphismProperty.of_isPullback (P := @PrestableFamily) pb hπ
  have : PrestableFamily (C ↘ Spec (.of L)) := hq'
  have : Etale m := inferInstanceAs (Etale (Spec.algebraMap R L))
  let G := pullback.lift g τ eq
  have Gp : G ≫ p = g := pullback.lift_fst _ _ _
  have Gq : G ≫ q = τ := pullback.lift_snd _ _ _
  have : Etale (G ≫ p) := by rw [Gp]; exact hg
  have : Etale G := Etale.of_comp G p
  have : G.IsOver (Spec (.of L)) := ⟨Gq⟩
  have : SyntomicOfRelativeDimension 1 (W ↘ Spec (.of L)) := by
    change SyntomicOfRelativeDimension 1 τ
    rw [← Gq]
    exact syntomicOfRelativeDimension_comp 0 G (m := 1) q
  have out : G (w (closedPoint ℂ)) ∉ q.smoothLocus := by
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback pb (.inl inferInstance)]
    change p (G (w (closedPoint ℂ))) ∉ π.smoothLocus
    rw [← Scheme.Hom.comp_apply,Gp,← Scheme.Hom.comp_apply,wx]
    exact sing
  let b' := pullback.lift b (Q.hom ≫ z) (show b ≫ π = (Q.hom ≫ z) ≫ m by rw [Category.assoc,zr,hb])
  let k' := pullback.lift k (B.hom ≫ z) (show k ≫ π = (B.hom ≫ z) ≫ m by rw [Category.assoc,zr,hk])
  have bp : b' ≫ p = b := pullback.lift_fst _ _ _
  have bq : b' ≫ q = Q.hom ≫ z := pullback.lift_snd _ _ _
  have kp : k' ≫ p = k := pullback.lift_fst _ _ _
  have kq : k' ≫ q = B.hom ≫ z := pullback.lift_snd _ _ _
  have : Mono b' := mono_of_mono_fac bp
  have : Mono k' := mono_of_mono_fac kp
  let σ' := asIso (pullback.map π m π m σ.hom (𝟙 _) (𝟙 _) (by rw [Category.comp_id,hσ]) (by simp))
  have sp : σ'.hom ≫ p = p ≫ σ.hom := pullback.lift_fst _ _ _
  have sq : σ'.hom ≫ q = q := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have eQ : e ≫ Q.hom = Q.hom := by
    rw [← hj,← Category.assoc,he,Category.assoc,φ.hom.hom_comp_toBase]
  have eb' : e ≫ b' = b' ≫ σ'.hom := by
    apply pb.hom_ext
    · rw [Category.assoc,bp,Category.assoc,sp,← Category.assoc,bp,eb]
    · rw [Category.assoc,bq,Category.assoc,sq,bq,← Category.assoc,eQ]
  have ks' : k' ≫ σ'.hom = k' := by
    apply pb.hom_ext
    · rw [Category.assoc,sp,← Category.assoc,kp,ks]
    · rw [Category.assoc,sq]
  have wb : w ≫ G = s ≫ b' := by
    apply pb.hom_ext
    · rw [Category.assoc,Gp,wx,Category.assoc,bp]
    · rw [Category.assoc,Gq,wz,Category.assoc,bq,← Category.assoc,hq,Category.id_comp]
  have wk : w ≫ G = t ≫ k' := by
    apply pb.hom_ext
    · rw [Category.assoc,Gp,wx,meet,Category.assoc,kp]
    · rw [Category.assoc,Gq,wz,Category.assoc,kq,← Category.assoc,ht,Category.id_comp]
  obtain ⟨D,d,hd,y,hy⟩ := test φ lift e he s hq se a ρ (m ≫ base)
    (by change z ≫ m ≫ base = _; rw [← Category.assoc,zr,split]) ha G ψ rfl b' k' bq kq
    σ' sq eb' ks' w wb wk origin out
  refine ⟨L,_,_,et,C,inferInstance,hq',p,pb,D,d,hd,y,?_⟩
  have hpoint : p (G (w (closedPoint ℂ))) = (s ≫ b) (closedPoint ℂ) := by
    rw [← Scheme.Hom.comp_apply,Gp,← Scheme.Hom.comp_apply,wx]
  exact (congrArg (fun u => p u) hy).trans hpoint

end HodgeAtoms
