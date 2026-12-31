module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open IntegralSubstack

universe u

/-- Transport an étale atlas of a two-fibre product and restrict a compatible
scheme chart along an open immersion, keeping the two projection diagrams. -/
@[blueprint "retarget_etale_product_chart"]
theorem retargetEtaleProductChart {B B' : Scheme.{u}}
    (S : StackOver B) (S' : StackOver B')
    (Z : ClosedSubstack S.X) (Z' : ClosedSubstack S'.X)
    (V V' W W' : StackInGroupoids.{u})
    (ν : StackInGroupoids.Hom S.X W) (ν' : StackInGroupoids.Hom S'.X W')
    (j : StackInGroupoids.Hom V W) (j' : StackInGroupoids.Hom V' W')
    (hS : S'.X = S.X) (hV : V' = V) (hW : W = W')
    (hν : HEq ν' (Eq.ndrec (motive := fun Y : StackInGroupoids.{u} =>
      StackInGroupoids.Hom S.X Y) ν hW))
    (hj : HEq j' (Eq.ndrec (motive := fun Y : StackInGroupoids.{u} =>
      StackInGroupoids.Hom V Y) j hW))
    (hZ : Z.objects.prop = ⊤) (hZ' : Z'.objects.prop = ⊤) (hz : Z.toStack = Z'.toStack)
    (U T : Scheme.{u}) (a : T ⟶ U) (Q : T.Opens)
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν j))
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (v : StackInGroupoids.Hom (schemeStack T) V)
    (z : StackInGroupoids.Hom (schemeStack T) Z.toStack)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hzEt : IsRepresentableWith (HoldsViaSome @Etale) z)
    (hvcomp : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν j))) v))
    (hzcomp : Nonempty (Pseudofunctor.StrongTrans.Modification
      (z.vcomp (ClosedSubstack.inclusionOver S Z).left)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν j))))) :
    ∃ (p' : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν' j'))
      (_hEt : IsRepresentableWith (HoldsViaSome @Etale) p')
      (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p')
      (v' : StackInGroupoids.Hom (schemeStack Q.toScheme) V')
      (z' : StackInGroupoids.Hom (schemeStack Q.toScheme) Z'.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) v' ∧
      IsRepresentableWith (HoldsViaSome @Etale) z' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Q.ι ≫ a))).vcomp
          (p'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν' j'))) v') ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (z'.vcomp (ClosedSubstack.inclusionOver S' Z').left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Q.ι ≫ a))).vcomp
          (p'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν' j')))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification (v'.vcomp j')
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp
          (Eq.ndrec (motive := fun Y : StackInGroupoids.{u} =>
            StackInGroupoids.Hom (schemeStack T) Y) (v.vcomp j) hW))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification z'
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp
          (Eq.ndrec (motive := fun Y : StackInGroupoids.{u} =>
            StackInGroupoids.Hom (schemeStack T) Y) z hz))) := by
  -- Heterogeneous equality of an `Eq.ndrec` transport with the original term.
  have heq_ndrec_hom : ∀ {V Z₁ Z₂ : StackInGroupoids.{u}} (h : Z₁ = Z₂)
      (a : StackInGroupoids.Hom V Z₁),
      HEq (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom V Z) a h) a := by
    intro V Z₁ Z₂ h a
    subst h
    exact HEq.rfl
  have heq_ndrec_p : ∀ {F G : SchPseudofunctor.{u}} (h : F = G)
      (x : (schemeStack U).toSchPseudofunctor.StrongTrans F),
      HEq (Eq.ndrec (motive := fun F : SchPseudofunctor.{u} =>
        (schemeStack U).toSchPseudofunctor.StrongTrans F) x h) x := by
    intro F G h x
    subst h
    exact HEq.rfl
  have hνheq : HEq ν' ν := hν.trans (heq_ndrec_hom hW ν)
  have hjheq : HEq j' j := hj.trans (heq_ndrec_hom hW j)
  -- The two fibre products are equal as pseudofunctors.
  have hTF : TauCeti.Stack.twoFiberProduct.{u + 1, u} ν' j' =
      TauCeti.Stack.twoFiberProduct.{u + 1, u} ν j := by
    have key : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : StackInGroupoids.{u}}
        (ν₁ : StackInGroupoids.Hom X₁ Z₁) (ν₂ : StackInGroupoids.Hom X₂ Z₂)
        (j₁ : StackInGroupoids.Hom Y₁ Z₁) (j₂ : StackInGroupoids.Hom Y₂ Z₂),
        X₂ = X₁ → Y₂ = Y₁ → Z₁ = Z₂ → HEq ν₂ ν₁ → HEq j₂ j₁ →
        TauCeti.Stack.twoFiberProduct.{u + 1, u} ν₂ j₂ =
          TauCeti.Stack.twoFiberProduct.{u + 1, u} ν₁ j₁ := by
      intro X₁ X₂ Y₁ Y₂ Z₁ Z₂ ν₁ ν₂ j₁ j₂ hX hY hZ hνe hje
      subst hX
      subst hY
      subst hZ
      have eν : ν₂ = ν₁ := eq_of_heq hνe
      have ej : j₂ = j₁ := eq_of_heq hje
      subst eν
      subst ej
      rfl
    exact key ν ν' j j' hS hV hW hνheq hjheq
  let p' : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν' j') :=
    Eq.ndrec (motive := fun F : SchPseudofunctor.{u} =>
      (schemeStack U).toSchPseudofunctor.StrongTrans F) p hTF.symm
  have hp'heq : HEq p' p := heq_ndrec_p hTF.symm p
  -- Restrictions of `v` and `z` to `Q`, transported to the primed stacks.
  let rv : StackInGroupoids.Hom (schemeStack Q.toScheme) V :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp v
  let rz : StackInGroupoids.Hom (schemeStack Q.toScheme) Z.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp z
  let v' : StackInGroupoids.Hom (schemeStack Q.toScheme) V' :=
    Eq.ndrec (motive := fun Y : StackInGroupoids.{u} =>
      StackInGroupoids.Hom (schemeStack Q.toScheme) Y) rv hV.symm
  let z' : StackInGroupoids.Hom (schemeStack Q.toScheme) Z'.toStack :=
    Eq.ndrec (motive := fun Y : StackInGroupoids.{u} =>
      StackInGroupoids.Hom (schemeStack Q.toScheme) Y) rz hz
  have hv'heq : HEq v' rv := heq_ndrec_hom hV.symm rv
  have hz'heq : HEq z' rz := heq_ndrec_hom hz rz
  -- Representability transports along equalities of the target pseudofunctor.
  have repTransport : ∀ (P : BaseHomProperty.{u})
      {A F G : SchPseudofunctor.{u}} (h : F = G)
      {f : A.StrongTrans F} {g : A.StrongTrans G},
      HEq g f → IsRepresentableWith P f → IsRepresentableWith P g := by
    intro P A F G h f g hg hf
    subst h
    have e : g = f := eq_of_heq hg
    subst e
    exact hf
  have hp'Et : IsRepresentableWith (HoldsViaSome @Etale) p' :=
    repTransport _ hTF.symm hp'heq hp
  have hp'Surj : IsRepresentableWith (HoldsViaSome @Surjective) p' :=
    repTransport _ hTF.symm hp'heq hp'
  -- The restrictions are representable étale: an open immersion is étale.
  have hrvEt : IsRepresentableWith (HoldsViaSome @Etale) rv :=
    compositionRepresentableEtale _ v
      (schemeStackMap_openImmersion_representableEtale Q.ι) hv
  have hv'Et : IsRepresentableWith (HoldsViaSome @Etale) v' :=
    repTransport _ (congrArg (fun Y : StackInGroupoids.{u} =>
      Y.toSchPseudofunctor) hV.symm) hv'heq hrvEt
  have hrzEt : IsRepresentableWith (HoldsViaSome @Etale) rz :=
    compositionRepresentableEtale _ z
      (schemeStackMap_openImmersion_representableEtale Q.ι) hzEt
  have hz'Et : IsRepresentableWith (HoldsViaSome @Etale) z' :=
    repTransport _ (congrArg (fun Y : StackInGroupoids.{u} =>
      Y.toSchPseudofunctor) hz) hz'heq hrzEt
  -- The inclusion-compatibility for `z'`: both sides are the same transport.
  have hgoal6 : Nonempty (Pseudofunctor.StrongTrans.Modification z'
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp
        (Eq.ndrec (motive := fun Y : StackInGroupoids.{u} =>
          StackInGroupoids.Hom (schemeStack T) Y) z hz))) := by
    have key : ∀ {Y₁ Y₂ : StackInGroupoids.{u}} (hY : Y₁ = Y₂)
        (b : StackInGroupoids.Hom (schemeStack T) Y₁)
        (b' : StackInGroupoids.Hom (schemeStack T) Y₂)
        (a : StackInGroupoids.Hom (schemeStack Q.toScheme) Y₂),
        HEq b' b →
        HEq a ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp b) →
        Nonempty (Pseudofunctor.StrongTrans.Modification a
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp b')) := by
      intro Y₁ Y₂ hY b b' a hb ha
      subst hY
      have eb : b' = b := eq_of_heq hb
      have ea : a = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp b :=
        eq_of_heq ha
      subst eb
      subst ea
      exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
    exact key hz z _ z' (heq_ndrec_hom hz z) hz'heq
  -- The compatibility of `v' ≫ j'` is the associator after transport.
  have hgoal5 : Nonempty (Pseudofunctor.StrongTrans.Modification (v'.vcomp j')
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp
        (Eq.ndrec (motive := fun Y : StackInGroupoids.{u} =>
          StackInGroupoids.Hom (schemeStack T) Y) (v.vcomp j) hW))) := by
    have key : ∀ {Y₁ Y₂ Z₁ Z₂ : StackInGroupoids.{u}}
        (vv : StackInGroupoids.Hom (schemeStack T) Y₁)
        (vv' : StackInGroupoids.Hom (schemeStack Q.toScheme) Y₂)
        (jj : StackInGroupoids.Hom Y₁ Z₁) (jj' : StackInGroupoids.Hom Y₂ Z₂)
        (b' : StackInGroupoids.Hom (schemeStack T) Z₂),
        Y₂ = Y₁ → Z₁ = Z₂ → HEq jj' jj →
        HEq vv' ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp vv) →
        HEq b' (vv.vcomp jj) →
        Nonempty (Pseudofunctor.StrongTrans.Modification (vv'.vcomp jj')
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp b')) := by
      intro Y₁ Y₂ Z₁ Z₂ vv vv' jj jj' b' hY hZ hjj hvv hb
      subst hY
      subst hZ
      have ej : jj' = jj := eq_of_heq hjj
      have ev : vv' = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp vv :=
        eq_of_heq hvv
      have eb : b' = vv.vcomp jj := eq_of_heq hb
      subst ej
      subst ev
      subst eb
      exact ⟨(Pseudofunctor.StrongTrans.associator _ _ _).hom.as⟩
    exact key v v' j j' _ hV hW hjheq hv'heq
      (heq_ndrec_hom hW (v.vcomp j))
  -- The two closed-substack inclusions are heterogeneously equal: both object
  -- properties are `⊤`, hence equal after identifying the ambient stacks.
  have hincl_heq : HEq (ClosedSubstack.inclusionOver S' Z').left
      (ClosedSubstack.inclusionOver S Z).left := by
    letI : Z.objects.IsClosedUnderMapObj := Z.isClosedUnderMapObj
    letI : Z'.objects.IsClosedUnderMapObj := Z'.isClosedUnderMapObj
    have key : ∀ {X X' : StackInGroupoids.{u}}
        {P : X.toSchPseudofunctor.ObjectProperty}
        {P' : X'.toSchPseudofunctor.ObjectProperty}
        (hX : X' = X) (hP : P.prop = ⊤) (hP' : P'.prop = ⊤)
        [P.IsClosedUnderMapObj] [P'.IsClosedUnderMapObj],
        HEq P'.ι P.ι := by
      intro X X' P P' hX hP hP' inst inst'
      subst hX
      have hprop : P'.prop = P.prop := by rw [hP', hP]
      cases P
      cases P'
      simp only [] at hprop
      subst hprop
      exact HEq.rfl
    exact key hS hZ hZ'
  -- The second-projection diagram for `p'`, by whiskering the original diagram.
  have hgoal3 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Q.ι ≫ a))).vcomp
        (p'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν' j'))) v') := by
    have key : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : StackInGroupoids.{u}}
        (ν₁ : StackInGroupoids.Hom X₁ Z₁) (ν₂ : StackInGroupoids.Hom X₂ Z₂)
        (j₁ : StackInGroupoids.Hom Y₁ Z₁) (j₂ : StackInGroupoids.Hom Y₂ Z₂)
        (p₁ : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν₁ j₁))
        (p₂ : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν₂ j₂))
        (v₁ : StackInGroupoids.Hom (schemeStack T) Y₁)
        (v₂ : StackInGroupoids.Hom (schemeStack Q.toScheme) Y₂),
        X₂ = X₁ → Y₂ = Y₁ → Z₁ = Z₂ → HEq ν₂ ν₁ → HEq j₂ j₁ → HEq p₂ p₁ →
        HEq v₂ ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp v₁) →
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
            (p₁.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν₁ j₁))) v₁) →
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Q.ι ≫ a))).vcomp
            (p₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν₂ j₂))) v₂) := by
      intro X₁ X₂ Y₁ Y₂ Z₁ Z₂ ν₁ ν₂ j₁ j₂ p₁ p₂ v₁ v₂ hX hY hZ hνe hje hpe hve hcomp
      subst hX
      subst hY
      subst hZ
      have eν : ν₂ = ν₁ := eq_of_heq hνe
      have ej : j₂ = j₁ := eq_of_heq hje
      subst eν
      subst ej
      have ep : p₂ = p₁ := eq_of_heq hpe
      have ev : v₂ = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp v₁ :=
        eq_of_heq hve
      subst ep
      subst ev
      obtain ⟨hm⟩ := hcomp
      rw [yoneda.map_comp]
      exact ⟨((Pseudofunctor.StrongTrans.whiskerRight
        (Pseudofunctor.ofPresheafMapComp (yoneda.map Q.ι) (yoneda.map a)).hom _).as).vcomp
        ((Pseudofunctor.StrongTrans.associator _ _ _).hom.as.vcomp
          (Pseudofunctor.StrongTrans.whiskerLeft _ ⟨hm⟩).as)⟩
    exact key ν ν' j j' p p' v v' hS hV hW hνheq hjheq hp'heq hv'heq hvcomp
  -- The first-projection diagram for `p'`, by whiskering the original diagram.
  have hgoal4 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (z'.vcomp (ClosedSubstack.inclusionOver S' Z').left)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Q.ι ≫ a))).vcomp
        (p'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν' j')))) := by
    have key : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ C₁ C₂ : StackInGroupoids.{u}}
        (ν₁ : StackInGroupoids.Hom X₁ Z₁) (ν₂ : StackInGroupoids.Hom X₂ Z₂)
        (j₁ : StackInGroupoids.Hom Y₁ Z₁) (j₂ : StackInGroupoids.Hom Y₂ Z₂)
        (p₁ : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν₁ j₁))
        (p₂ : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν₂ j₂))
        (i₁ : StackInGroupoids.Hom C₁ X₁) (i₂ : StackInGroupoids.Hom C₂ X₂)
        (z₁ : StackInGroupoids.Hom (schemeStack T) C₁)
        (z₂ : StackInGroupoids.Hom (schemeStack Q.toScheme) C₂),
        X₂ = X₁ → Y₂ = Y₁ → Z₁ = Z₂ → C₁ = C₂ → HEq ν₂ ν₁ → HEq j₂ j₁ →
        HEq p₂ p₁ → HEq i₂ i₁ →
        HEq z₂ ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp z₁) →
        Nonempty (Pseudofunctor.StrongTrans.Modification (z₁.vcomp i₁)
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
            (p₁.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν₁ j₁)))) →
        Nonempty (Pseudofunctor.StrongTrans.Modification (z₂.vcomp i₂)
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Q.ι ≫ a))).vcomp
            (p₂.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν₂ j₂)))) := by
      intro X₁ X₂ Y₁ Y₂ Z₁ Z₂ C₁ C₂ ν₁ ν₂ j₁ j₂ p₁ p₂ i₁ i₂ z₁ z₂
        hX hY hZ hC hνe hje hpe hie hze hcomp
      subst hX
      subst hY
      subst hZ
      subst hC
      have eν : ν₂ = ν₁ := eq_of_heq hνe
      have ej : j₂ = j₁ := eq_of_heq hje
      subst eν
      subst ej
      have ep : p₂ = p₁ := eq_of_heq hpe
      have ei : i₂ = i₁ := eq_of_heq hie
      have ez : z₂ = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Q.ι)).vcomp z₁ :=
        eq_of_heq hze
      subst ep
      subst ei
      subst ez
      obtain ⟨hm⟩ := hcomp
      rw [yoneda.map_comp]
      exact ⟨(Pseudofunctor.StrongTrans.associator _ _ _).hom.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerLeft _ ⟨hm⟩).as.vcomp
          ((Pseudofunctor.StrongTrans.associator _ _ _).inv.as.vcomp
            (Pseudofunctor.StrongTrans.whiskerRight
              (Pseudofunctor.ofPresheafMapComp (yoneda.map Q.ι)
                (yoneda.map a)).inv _).as))⟩
    exact key ν ν' j j' p p'
      (ClosedSubstack.inclusionOver S Z).left
      (ClosedSubstack.inclusionOver S' Z').left z z' hS hV hW hz hνheq hjheq
      hp'heq hincl_heq hz'heq hzcomp
  exact ⟨p', hp'Et, hp'Surj, v', z', hv'Et, hz'Et, hgoal3, hgoal4, hgoal5, hgoal6⟩

end HodgeAtoms.Stack
