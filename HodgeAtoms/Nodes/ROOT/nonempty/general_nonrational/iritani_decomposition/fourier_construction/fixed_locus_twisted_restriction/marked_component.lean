module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_jet
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component

public section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace HodgeAtoms

/-- At a rational point, a single relative split lift detects every
element of the local ring modulo the square of its maximal ideal. -/
theorem bigJFixed_stalk_augmentation {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _)
    (e : X ⟶ X)
    (fix : ∀ N : ModuleCat.{0} K,
      letI : Module (MulOpposite K) N := Module.compHom N (RingEquiv.toOpposite K).symm.toRingHom
      letI : IsCentralScalar K N := ⟨fun _ _ => rfl⟩
      ∀ v : Spec (.of (TrivSqZeroExt K N)) ⟶ X,
        v ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K N)) →
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K N).toRingHom) ≫ v = s → v ≫ e = v) :
    let x := s (closedPoint K)
    ∀ f : X.presheaf.stalk x ⟶ X.presheaf.stalk x,
      Spec.map f ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ e →
      ∀ a, f.hom a - a ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  intro x f hf
  let R := X.presheaf.stalk x
  let ε : R ⟶ CommRingCat.of K := Scheme.stalkClosedPointTo s
  have eq : Spec.map ε ≫ X.fromSpecStalk x = s := Scheme.Spec_stalkClosedPointTo_fromSpecStalk s
  obtain ⟨a,ha⟩ := Spec.map_surjective (X.fromSpecStalk x ≫ p)
  have ae : a ≫ ε = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,ha,← Category.assoc,eq,hs,Spec.map_id]
  let : Algebra K (X.presheaf.stalk x) := a.hom.toAlgebra
  let e : R →ₐ[K] K := { ε.hom with commutes' := fun k => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ae) k }
  have ker : RingHom.ker e.toRingHom = maximalIdeal R :=
    ker_eq_maximalIdeal _ (fun k => ⟨algebraMap K R k,e.commutes k⟩)
  obtain ⟨N,j,fst,inl,sep⟩ := bigJFixed_first_jet e
  let : Module (MulOpposite K) N := Module.compHom N (RingEquiv.toOpposite K).symm.toRingHom
  let : IsCentralScalar K N := ⟨fun _ _ => rfl⟩
  let l : R ⟶ CommRingCat.of (TrivSqZeroExt K N) := CommRingCat.ofHom j
  have pr : (Spec.map l ≫ X.fromSpecStalk x) ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K N)) := by
    rw [Category.assoc,← ha,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext inl)
  have ef : l ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K N).toRingHom = ε :=
    CommRingCat.hom_ext (RingHom.ext fst)
  have hz : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K N).toRingHom) ≫
      Spec.map l ≫ X.fromSpecStalk x = s := by
    rw [← Category.assoc,← Spec.map_comp,ef,eq]
  have jf : f ≫ l = l := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp,Category.assoc,hf,← Category.assoc]
    exact fix N _ pr hz
  rw [ker] at sep
  intro y
  exact sep _ _ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom jf) y)

/-- If a tame periodic symmetry fixes every first-order lift of a
rational marking it fixes each integral component through the marking. -/
theorem bigJFixed_marked_component {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) [IsSeparated p] (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _)
    (e : X ⟶ X) (he : e ≫ p = p) (se : s ≫ e = s)
    [IsNoetherianRing (X.presheaf.stalk (s (closedPoint K)))]
    (n : ℕ) (period : End.of e ^ n = 1) (unit : IsUnit (n : X.presheaf.stalk (s (closedPoint K))))
    (fix : ∀ N : ModuleCat.{0} K,
      letI : Module (MulOpposite K) N := Module.compHom N (RingEquiv.toOpposite K).symm.toRingHom
      letI : IsCentralScalar K N := ⟨fun _ _ => rfl⟩
      ∀ v : Spec (.of (TrivSqZeroExt K N)) ⟶ X,
        v ≫ p = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K N)) →
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K N).toRingHom) ≫ v = s → v ≫ e = v) :
    ∀ {Z : Scheme.{0}} [IsIntegral Z] (j : Z ⟶ X), s (closedPoint K) ∈ Set.range j → j ≫ e = j := by
  let x : X := s (closedPoint K)
  have hx : e x = x := by exact congrArg (fun a : Spec (.of K) ⟶ X => a (closedPoint K)) se
  let f := (X.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom ≫ e.stalkMap x
  have cot := bigJFixed_stalk_augmentation p s hs e fix f (bigJFixed_germ_projection e x hx)
  intro Z _ j hj
  exact bigJFixed_fixed_component p e he x hx n period unit
    (fun a => Ideal.pow_le_self (by decide : 2 ≠ 0) (cot a)) (fun a _ => cot a) j hj

end HodgeAtoms

