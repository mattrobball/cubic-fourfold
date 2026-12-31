module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_duality
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_contraction
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tangent_form

public section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A strict degree-zero identification carries the dual obstruction arrow
on every affine test to contraction against the chart differential. -/
theorem coneSpecialization_tangentCondition
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i] [IsAffine c.U]
    (Ω : QuasicoherentSheaf c.U) (diff : c.i.conormal.obj ⟶ Ω.obj)
    [Module.Finite Γ(c.U, ⊤) Γ(Ω.obj, ⊤)] [Module.Projective Γ(c.U, ⊤) Γ(Ω.obj, ⊤)]
    {N₀ N : StackFiniteLocallyFreeModule X} (g : N₀.carrier ⟶ N.carrier) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let V := op (Over.mk (𝟙 Z))
    let D := SheafOfModules.restrictScalars (structureSheafComparison X).hom
    let L := fun M => D.obj (stackFiniteLocallyFree_toEtale M)
    let j := Functor.elementsMk Z.V.obj (op c.U) (𝟙 c.U)
    ∀ (k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤))
      (_ : ∀ M : StackFiniteLocallyFreeModule X,
        ∃ e : (L M).val.obj (op Z) ≃+ M.carrier.val.obj (op c.point),
          (∀ (r : R.obj.obj (op Z)) x, e (r • x) = k r • e x) ∧
          ∀ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier Z),
            e (stackFiniteLocallyFree_toEtaleSection M (op Z) t) = t.1 j)
      {Y Y₀ : SheafOfModules.{1} (ringCatSheaf R)} (d : Y ⟶ Y₀)
      (b : L N ≅ Y.dual) (b₀ : L N₀ ≅ Y₀.dual)
      (_ : D.map (stackFiniteLocallyFree_toEtaleMap g) ≫ b.hom =
        b₀.hom ≫ (MonoidalClosed.pre d).app (SheafOfModules.unit (ringCatSheaf R)))
      {n m : ℕ}
      (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
      (π : Fin n → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π i ≫ ι i = 𝟙 _)
      (ι₀ : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y₀.over Z))
      (π₀ : Fin m → (Y₀.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π₀ i ≫ ι₀ i = 𝟙 _)
      (t : Fin n → Y.val.obj (op Z))
      (u : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z))
      (s : Fin n → N.carrier.val.obj (op c.point))
      (_ : ∀ i, (ι i).val.app V (1 : R.obj.obj (op Z)) = t i)
      (_ : ∀ i h, evaluateSheafDualSection R Y Z (t h)
          (b.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (u i))) =
        (π i).val.app V ((ι h).val.app V (1 : R.obj.obj (op Z))))
      (_ : ∀ i, (u i).1 j = s i)
      {A : Type} [AddCommGroup A] [Module Γ(c.U, ⊤) A]
      [Module.Finite Γ(c.U, ⊤) A] [Module.Projective Γ(c.U, ⊤) A]
      (a : Y.val.obj (op Z) ≃+ A) (a₀ : Y₀.val.obj (op Z) ≃+ Γ(Ω.obj, ⊤))
      (_ : ∀ (r : R.obj.obj (op Z)) x, a (r • x) = k r • a x)
      (_ : ∀ (r : R.obj.obj (op Z)) x, a₀ (r • x) = k r • a₀ x)
      (w : Fin n → Γ(c.i.conormal.obj, ⊤))
      (_ : ∀ i, a₀ (d.val.app (op Z) (t i)) = Scheme.Modules.Hom.app diff ⊤ (w i))
      (z : X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ c.point) [IsAffine z.base],
      let T := Over.mk (c.pointBase ψ)
      let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op z)
      let F := fun r : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from r i) •
        (show N.carrier.val.obj (op z) from N.carrier.val.map ψ.op (s i))
      ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ 𝟙_ T.left.Modules,
        g.val.app (op z) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
            (T.hom.pullbackSections c.i.conormal.obj ⊤ (w i))) := by
  intro R Z V D L j k hk Y Y₀ d b b₀ hg n m ι π h ι₀ π₀ h₀ t u s ht hu hs
  intro A _ _ _ _ a a₀ ha ha₀ w hw z ψ _ T O F y
  let δ : A →ₗ[Γ(c.U, ⊤)] Γ(Ω.obj, ⊤) :=
    { toFun := fun x => a₀ (d.val.app (op Z) (a.symm x))
      map_add' := by intros; simp
      map_smul' := by
        intro r x
        obtain ⟨r,rfl⟩ := k.surjective r
        obtain ⟨x,rfl⟩ := a.surjective x
        rw [← ha, a.symm_apply_apply, a.symm_apply_apply, map_smul, ha₀]
        rfl }
  have hδ (x) : δ (a x) = a₀ (d.val.app (op Z) x) := by simp [δ]
  obtain ⟨l,l₀,hl,hbasis⟩ := regularSpecialization_frameDuality c g k hk d b b₀ hg
    ι π h ι₀ π₀ h₀ t u s ht hu hs a a₀ ha ha₀ δ hδ
  let := ψ.base.appTop.hom.toAlgebra
  obtain ⟨E,J,hg',he⟩ := regularSpecialization_testArrow g ψ l l₀ δ hl (RingEquiv.refl Γ(c.U, ⊤))
  let q : Γ(Ω.obj, ⊤) →ₛₗ[ψ.base.appTop.hom] Γ(z.base, ⊤) :=
    { toFun := J y
      map_add' := map_add _
      map_smul' := fun r x => (J y).map_smul r x }
  obtain ⟨v,hv⟩ := regularSpecialization_tangentForm T.hom Ω.obj q
  refine ⟨v, E.injective ?_⟩
  have eq (i : Fin n) : (show Γ(T.left, ⊤) from
      ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
        (T.hom.pullbackSections c.i.conormal.obj ⊤ (w i))) = E (g.val.app (op z) y) (a (t i)) := by
    rw [hg', hδ, hw]
    refine Eq.trans ?_ (hv (Scheme.Modules.Hom.app diff ⊤ (w i)))
    exact congrArg (v.app ⊤) (T.hom.pullbackSections_naturality c.i.conormal.obj ⊤ diff (w i))
  unfold F
  simp_rw [eq]
  exact (regularSpecialization_frameSum (R := Γ(c.U, ⊤)) (L := Γ(z.base, ⊤))
    (fun i => a (t i)) (fun i => l (s i)) hbasis
    (fun i r => (show O from r) • (show N.carrier.val.obj (op z) from N.carrier.val.map ψ.op (s i)))
    E.toAddMonoidHom (fun i => he (s i)) (E (g.val.app (op z) y))).symm

end HodgeAtoms.Stack
