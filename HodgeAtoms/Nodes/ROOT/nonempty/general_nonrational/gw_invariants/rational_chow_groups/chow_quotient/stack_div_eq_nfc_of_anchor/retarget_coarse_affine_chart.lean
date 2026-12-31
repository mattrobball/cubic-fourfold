module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairNativeComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open IntegralSubstack

universe u

/-- A dominant chart into one selected dense coarse affine transfers to the other
on every sufficiently small open neighbourhood of its generic point. -/
@[blueprint "retarget_coarse_affine_chart"]
theorem retargetCoarseAffineChart {B B' : Scheme.{u}}
    [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    [B'.IsSeparated] [CompactSpace B'] [IsLocallyNoetherian B']
    (X : StackOver B) (X' : StackOver B')
    (W : IntegralClosedSubstack X) (W' : IntegralClosedSubstack X')
    (h : W.W.toStack = W'.W.toStack)
    (T : Scheme.{u}) [AlgebraicGeometry.IsIntegral T]
    (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack)
    (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1) [IsDominant g]
    (hchart : Nonempty (Pseudofunctor.StrongTrans.Modification
      (t.vcomp (selectedCoarseDenseAffineOpen X W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1)))) :
    let A := selectedCoarseDenseAffineOpen X W
    let A' := selectedCoarseDenseAffineOpen X' W'
    letI : AlgebraicGeometry.IsIntegral A.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
    letI : AlgebraicGeometry.IsIntegral A'.2.2.1 := (selectedCoarseDenseAffineOpen_properties X' W').2.2
    ∃ (e : substackFunctionField X W ≃+* substackFunctionField X' W') (O : T.Opens),
      genericPoint T ∈ O ∧ ∀ (Q : T.Opens), Q ≤ O → genericPoint T ∈ Q →
      ∃ (_hQ : AlgebraicGeometry.IsIntegral Q.toScheme) (_hd : IsDominant Q.ι)
        (g' : Q.toScheme ⟶ A'.2.2.1) (_hg' : IsDominant g'),
        (∀ t' : StackInGroupoids.Hom (schemeStack Q.toScheme) W'.W.toStack,
          Nonempty (Pseudofunctor.StrongTrans.Modification t'
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp
              (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
                StackInGroupoids.Hom (schemeStack T) Z) t h))) →
          Nonempty (Pseudofunctor.StrongTrans.Modification (t'.vcomp A'.2.1.left)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g' ≫ A'.2.2.2.1)))) ∧
        ∀ x : A.2.2.1.functionField,
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g') (e x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap Q.ι)
              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g) x) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X' W').2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X' W').2.2
  set hπ2 : StackInGroupoids.Hom W.W.toStack
      (ofAlgSpace (selectedCoarseDenseAffineOpen X' W').1.left) :=
    Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
      StackInGroupoids.Hom Z (ofAlgSpace (selectedCoarseDenseAffineOpen X' W').1.left))
      (selectedCoarseDenseAffineOpen X' W').2.1.left h.symm with hπ2def
  have hPtransport : ∀ {Z₁ Z₂ : StackInGroupoids.{u}} (hh : Z₁ = Z₂)
      (π₁ : StackInGroupoids.Hom Z₁
        (ofAlgSpace (selectedCoarseDenseAffineOpen X' W').1.left))
      (π₂ : StackInGroupoids.Hom Z₂
        (ofAlgSpace (selectedCoarseDenseAffineOpen X' W').1.left)),
      π₂ = Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom Z (ofAlgSpace (selectedCoarseDenseAffineOpen X' W').1.left))
        π₁ hh →
      (((∀ (A : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) (g : StackInGroupoids.Hom Z₁ (ofAlgSpace A)),
          ∃! f : (selectedCoarseDenseAffineOpen X' W').1.left ⟶ A,
            Nonempty (Pseudofunctor.StrongTrans.Modification
              (π₁.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) g)) ∧
        IsGeometricPointBijection Z₁ (selectedCoarseDenseAffineOpen X' W').1.left π₁) ↔
      ((∀ (A : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) (g : StackInGroupoids.Hom Z₂ (ofAlgSpace A)),
          ∃! f : (selectedCoarseDenseAffineOpen X' W').1.left ⟶ A,
            Nonempty (Pseudofunctor.StrongTrans.Modification
              (π₂.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) g)) ∧
        IsGeometricPointBijection Z₂ (selectedCoarseDenseAffineOpen X' W').1.left π₂)) := by
    intro Z₁ Z₂ hh π₁ π₂ hπ
    subst hh
    subst hπ
    exact Iff.rfl
  have hπ2eq : (selectedCoarseDenseAffineOpen X' W').2.1.left =
      Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom Z (ofAlgSpace (selectedCoarseDenseAffineOpen X' W').1.left))
        hπ2 h := by
    have hgen : ∀ {Z₁ Z₂ : StackInGroupoids.{u}} (hh : Z₁ = Z₂)
        (π : StackInGroupoids.Hom Z₂
          (ofAlgSpace (selectedCoarseDenseAffineOpen X' W').1.left)),
        Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom Z (ofAlgSpace (selectedCoarseDenseAffineOpen X' W').1.left))
          (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
            StackInGroupoids.Hom Z (ofAlgSpace (selectedCoarseDenseAffineOpen X' W').1.left))
            π hh.symm) hh = π := by
      intro Z₁ Z₂ hh π
      subst hh
      rfl
    exact (hgen h (selectedCoarseDenseAffineOpen X' W').2.1.left).symm.trans
      (by rw [hπ2def]; rfl)
  have hCoarse2 : coarseModuliSpaceDMStack (W.W.toStackOver X)
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.1
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen X' W').1.left hπ2 :=
    (hPtransport h hπ2 (selectedCoarseDenseAffineOpen X' W').2.1.left hπ2eq).mpr
      (selectedCoarseDenseAffineOpen X' W').2.2.2.2.2.2.2.1
  obtain ⟨eM, C, p₁, p₂, φ, hφmod, hφeq, hφ1, hφ2, hφd1, hφd2, hφff⟩ :=
    coarsePairNativeComparison (W.W.toStackOver X)
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.1
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen X W).1.left
      (selectedCoarseDenseAffineOpen X' W').1.left
      (selectedCoarseDenseAffineOpen X W).2.1.left hπ2
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.1 hCoarse2
      (selectedCoarseDenseAffineOpen X W).2.2.1
      (selectedCoarseDenseAffineOpen X' W').2.2.1
      (selectedCoarseDenseAffineOpen X W).2.2.2.1
      (selectedCoarseDenseAffineOpen X' W').2.2.2.1
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen X' W').2.2.2.2.2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.2.2
      (selectedCoarseDenseAffineOpen X' W').2.2.2.2.2.2.2.2.2.2
  haveI : IsOpenImmersion p₁ := hφ1
  haveI : IsOpenImmersion p₂ := hφ2
  haveI : Nonempty C := hφd1.nonempty
  haveI : AlgebraicGeometry.IsIntegral C := isIntegral_of_isOpenImmersion p₁
  haveI : IsDominant p₁ := ⟨hφd1⟩
  haveI : IsDominant p₂ := ⟨hφd2⟩
  set e : substackFunctionField X W ≃+* substackFunctionField X' W' := φ with hedef
  have heφ : ∀ x : (selectedCoarseDenseAffineOpen X W).2.2.1.functionField, e x = φ x :=
    fun _ => rfl
  set O : T.Opens := g ⁻¹ᵁ p₁.opensRange with hOdef
  refine ⟨e, O, ?_, ?_⟩
  · have hgenV : genericPoint (selectedCoarseDenseAffineOpen X W).2.2.1 ∈ p₁.opensRange := by
      obtain ⟨c₀⟩ : Nonempty C := inferInstance
      exact (genericPoint_specializes (p₁ c₀)).mem_open p₁.opensRange.isOpen
        (Scheme.Hom.mem_opensRange.mpr ⟨c₀, rfl⟩)
    show g (genericPoint T) ∈ p₁.opensRange
    rw [g.genericPoint_eq_of_isDominant]
    exact hgenV
  · intro Q hQO hQgen
    haveI : Nonempty Q.toScheme := ⟨⟨genericPoint T, hQgen⟩⟩
    haveI : AlgebraicGeometry.IsIntegral Q.toScheme := isIntegral_of_isOpenImmersion Q.ι
    haveI : IsDominant Q.ι := ⟨fun x => by
      have hmem : genericPoint T ∈ Set.range ⇑Q.ι := ⟨⟨genericPoint T, hQgen⟩, rfl⟩
      exact closure_mono (Set.singleton_subset_iff.mpr hmem)
        (genericPoint_specializes x).mem_closure⟩
    have hrange : Set.range ⇑(Q.ι ≫ g) ⊆ Set.range ⇑p₁ := by
      rintro _ ⟨q, rfl⟩
      have hq : Q.ι q ∈ O := hQO q.2
      exact Scheme.Hom.mem_opensRange.mp hq
    set hC : Q.toScheme ⟶ C := IsOpenImmersion.lift p₁ (Q.ι ≫ g) hrange with hCdef
    have hliftfac : hC ≫ p₁ = Q.ι ≫ g :=
      IsOpenImmersion.lift_fac p₁ (Q.ι ≫ g) hrange
    haveI : IsDominant (hC ≫ p₁) := by rw [hliftfac]; infer_instance
    haveI : IsDominant hC := IsDominant.of_comp_of_isOpenImmersion hC p₁
    haveI : IsDominant (hC ≫ p₂) := inferInstance
    refine ⟨inferInstance, inferInstance, hC ≫ p₂, inferInstance, ?_, ?_⟩
    · intro t' ht'
      obtain ⟨Γt'⟩ := ht'
      obtain ⟨Γchart⟩ := hchart
      obtain ⟨Γφ⟩ := hφmod
      set π₁ := (selectedCoarseDenseAffineOpen X W).2.1.left with hπ₁def
      set π₂' := (selectedCoarseDenseAffineOpen X' W').2.1.left with hπ₂'def
      set ιh := HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι) with hιhdef
      set eS := HodgeAtoms.Stack.ofPresheafHom eM.hom.hom with heSdef
      set tT : StackInGroupoids.Hom (schemeStack T) W'.W.toStack :=
        Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom (schemeStack T) Z) t h with htTdef
      haveI : ∀ a, IsIso (Γφ.app a) := fun a => Cat.Hom₂.isIso_of_isIso_app (Γφ.app a)
      have Γφinv : Pseudofunctor.StrongTrans.Modification hπ2 (π₁.vcomp eS) :=
        (Pseudofunctor.StrongTrans.isoMk (fun a => asIso (Γφ.app a))
          (fun f => Γφ.naturality f)).inv.as
      have stepA : Pseudofunctor.StrongTrans.Modification (t.vcomp hπ2)
          (t.vcomp (π₁.vcomp eS)) :=
        (Pseudofunctor.StrongTrans.whiskerLeft t ⟨Γφinv⟩).as
      have stepB : Pseudofunctor.StrongTrans.Modification ((t.vcomp π₁).vcomp eS)
          ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1)).vcomp eS) :=
        (Pseudofunctor.StrongTrans.whiskerRight ⟨Γchart⟩ eS).as
      have stepC : Pseudofunctor.StrongTrans.Modification (t'.vcomp π₂')
          ((ιh.vcomp tT).vcomp π₂') :=
        (Pseudofunctor.StrongTrans.whiskerRight ⟨Γt'⟩ π₂').as
      have stepD : Pseudofunctor.StrongTrans.Modification ((ιh.vcomp tT).vcomp π₂')
          (ιh.vcomp (tT.vcomp π₂')) :=
        (Pseudofunctor.StrongTrans.associator ιh tT π₂').hom.as
      have hcompEq : tT.vcomp π₂' = t.vcomp hπ2 := by
        have hgen : ∀ {Z₁ Z₂ : StackInGroupoids.{u}} (hh : Z₁ = Z₂)
            {S R : StackInGroupoids.{u}}
            (a : StackInGroupoids.Hom S Z₁) (b : StackInGroupoids.Hom Z₂ R),
            (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
              StackInGroupoids.Hom S Z) a hh).vcomp b =
              a.vcomp (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
                StackInGroupoids.Hom Z R) b hh.symm) := by
          intro Z₁ Z₂ hh S R a b
          subst hh
          rfl
        rw [htTdef, hπ2def]
        exact hgen h t π₂'
      have stepE : Pseudofunctor.StrongTrans.Modification (ιh.vcomp (tT.vcomp π₂'))
          (ιh.vcomp (t.vcomp hπ2)) := by
        rw [hcompEq]
        exact Pseudofunctor.StrongTrans.Modification.id _
      have stepF : Pseudofunctor.StrongTrans.Modification (ιh.vcomp (t.vcomp hπ2))
          (ιh.vcomp (t.vcomp (π₁.vcomp eS))) :=
        (Pseudofunctor.StrongTrans.whiskerLeft ιh ⟨stepA⟩).as
      have stepG : Pseudofunctor.StrongTrans.Modification
          (ιh.vcomp (t.vcomp (π₁.vcomp eS))) (ιh.vcomp ((t.vcomp π₁).vcomp eS)) :=
        (Pseudofunctor.StrongTrans.whiskerLeft ιh
          ⟨(Pseudofunctor.StrongTrans.associator t π₁ eS).inv.as⟩).as
      have stepH : Pseudofunctor.StrongTrans.Modification
          (ιh.vcomp ((t.vcomp π₁).vcomp eS))
          (ιh.vcomp ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1)).vcomp eS)) :=
        (Pseudofunctor.StrongTrans.whiskerLeft ιh ⟨stepB⟩).as
      have hpre : yoneda.map (hC ≫ p₂) ≫ (selectedCoarseDenseAffineOpen X' W').2.2.2.1 =
          yoneda.map Q.ι ≫ ((yoneda.map g ≫
            (selectedCoarseDenseAffineOpen X W).2.2.2.1) ≫ eM.hom.hom) := by
        simp only [yoneda.map_comp, Category.assoc]
        rw [hφeq, ← Category.assoc (yoneda.map hC) (yoneda.map p₁)
          ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫ eM.hom.hom),
          ← yoneda.map_comp, hliftfac, yoneda.map_comp, Category.assoc]
      have stepI1 : Pseudofunctor.StrongTrans.Modification
          (ιh.vcomp ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1)).vcomp eS))
          (ιh.vcomp (HodgeAtoms.Stack.ofPresheafHom
            ((yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1) ≫
              eM.hom.hom))) :=
        (Pseudofunctor.StrongTrans.whiskerLeft ιh
          ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp
            (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1)
            eM.hom.hom).inv.as⟩).as
      have stepI2 : Pseudofunctor.StrongTrans.Modification
          (ιh.vcomp (HodgeAtoms.Stack.ofPresheafHom
            ((yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1) ≫
              eM.hom.hom)))
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map Q.ι ≫ ((yoneda.map g ≫
              (selectedCoarseDenseAffineOpen X W).2.2.2.1) ≫ eM.hom.hom))) :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map Q.ι)
          ((yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1) ≫
            eM.hom.hom)).inv.as
      have stepI3 : Pseudofunctor.StrongTrans.Modification
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map Q.ι ≫ ((yoneda.map g ≫
              (selectedCoarseDenseAffineOpen X W).2.2.2.1) ≫ eM.hom.hom)))
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (hC ≫ p₂) ≫ (selectedCoarseDenseAffineOpen X' W').2.2.2.1)) := by
        rw [hpre]
        exact Pseudofunctor.StrongTrans.Modification.id _
      exact ⟨stepC.vcomp (stepD.vcomp (stepE.vcomp (stepF.vcomp
        (stepG.vcomp (stepH.vcomp (stepI1.vcomp (stepI2.vcomp stepI3)))))))⟩
    · intro x
      rw [heφ x]
      have h1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) (φ x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) x := hφff x
      have c1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (hC ≫ p₂)) (φ x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap hC)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) (φ x)) := by
        rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
        rfl
      have c2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap hC)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (hC ≫ p₁)) x := by
        rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
        rfl
      have c3 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Q.ι ≫ g)) x =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap Q.ι)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g) x) := by
        rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
        rfl
      have hffeq : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (hC ≫ p₁)) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Q.ι ≫ g)) := by
        congr 1
      rw [c1, h1, c2, hffeq, c3]

end HodgeAtoms.Stack
