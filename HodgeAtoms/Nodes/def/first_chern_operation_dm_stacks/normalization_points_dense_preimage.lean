module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a normalization datum `a` of an integral closed substack `W` of a stack `Y` over a
separated quasi-compact locally Noetherian scheme `B`, the continuous point-space map induced by
`a.nu` pulls back every dense open subset of `|W|` to a dense subset of `|a.source|`. -/
@[blueprint "normalization_points_dense_preimage"]
theorem normalization_points_dense_preimage
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (fPts : dmFiniteTypeProperStacks.points a.source.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t a.nu.left) s)
    (A : Set (dmFiniteTypeProperStacks.points W.W.toStack))
    (hAOpen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A)
    (hADense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A) :
    @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A) := by
  have hS_irred : @IrreducibleSpace (dmFiniteTypeProperStacks.points a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology a.source.X) := by
    -- transfer irreducibility along the continuous surjection from the whole point space
    let P : a.source.X.toSchPseudofunctor.ObjectProperty := a.sourceWhole.W.objects
    letI : P.IsClosedUnderMapObj := a.sourceWhole.W.isClosedUnderMapObj
    let φ : StackInGroupoids.Hom a.sourceWhole.W.toStack a.source.X := P.ι
    obtain ⟨f, hf_cont, hf_field⟩ := stackPoints_map_continuous φ
    have hSurj : Function.Surjective f := by
      intro y
      obtain ⟨⟨S, hS, x⟩, rfl⟩ := Quot.exists_rep y
      have hmem : P.prop (.mk (Opposite.op S)) x := by
        have h1 : a.sourceWhole.W.objects.prop = ⊤ := a.source_is_whole
        simp [P, h1]
      let x' : a.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (Opposite.op S)) :=
        ⟨x, hmem⟩
      refine ⟨Quot.mk _ ⟨S, hS, x'⟩, ?_⟩
      exact hf_field { S := S, isSpecOfField := hS, x := x' }
    have hPre : @IsPreirreducible (dmFiniteTypeProperStacks.points a.source.X)
        (dmFiniteTypeProperStacks.pointsTopology a.source.X) Set.univ := by
      intro U V hU hV hUne hVne
      rw [Set.univ_inter] at hUne hVne
      have hU' : @IsOpen (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) (f ⁻¹' U) :=
        @Continuous.isOpen_preimage _ _
          (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology a.source.X) f hf_cont _ hU
      have hV' : @IsOpen (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack) (f ⁻¹' V) :=
        @Continuous.isOpen_preimage _ _
          (dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology a.source.X) f hf_cont _ hV
      have hUne' : (f ⁻¹' U).Nonempty := by
        obtain ⟨u, hu⟩ := hUne
        obtain ⟨w, rfl⟩ := hSurj u
        exact ⟨w, hu⟩
      have hVne' : (f ⁻¹' V).Nonempty := by
        obtain ⟨v, hv⟩ := hVne
        obtain ⟨w, rfl⟩ := hSurj v
        exact ⟨w, hv⟩
      have hw := a.sourceWhole.irreducible.toPreirreducibleSpace.isPreirreducible_univ
        (f ⁻¹' U) (f ⁻¹' V) hU' hV' (by simpa using hUne') (by simpa using hVne')
      obtain ⟨w, hw⟩ := hw
      exact ⟨f w, by simp at hw ⊢; exact ⟨hw.1, hw.2⟩⟩
    obtain ⟨w0⟩ := a.sourceWhole.irreducible.toNonempty
    exact @IrreducibleSpace.mk _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (@PreirreducibleSpace.mk _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) hPre)
      ⟨f w0⟩
  have hLift : ∀ (f : dmFiniteTypeProperStacks.points a.birationalOpen.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
      (hf_eq : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) a.birationalOpen.X) (s : T),
        f (dmFiniteTypeProperStacks.pointOfScheme a.birationalOpen.X T t s) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t a.birationalOpenMap.left) s),
      ∀ v : dmFiniteTypeProperStacks.points a.birationalOpen.X,
      ∃ s : dmFiniteTypeProperStacks.points a.source.X, fPts s = f v := by
    intro f hf_eq v
    -- etale atlases for source and birational open
    obtain ⟨US, pS, hpSe, hpSs⟩ := a.sourceWhole.isDeligneMumford.exists_etale_atlas
    obtain ⟨UV, pV, hpVe, hpVs⟩ :=
      a.birationalOpenImmersion.2.1.exists_etale_atlas
    let AS : SmoothAtlas a.source.X.toSchPseudofunctor :=
      { U := US
        map := pS
        isSmooth := ⟨hpSe.1, hpSe.2.1, fun S s => by
          obtain ⟨R, π, hπ⟩ := hpSe.2.2 S s
          have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
          exact ⟨R, π, inferInstance⟩⟩
        isSurjective := hpSs }
    let AV : SmoothAtlas a.birationalOpen.X.toSchPseudofunctor :=
      { U := UV
        map := pV
        isSmooth := ⟨hpVe.1, hpVe.2.1, fun S s => by
          obtain ⟨R, π, hπ⟩ := hpVe.2.2 S s
          have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
          exact ⟨R, π, inferInstance⟩⟩
        isSurjective := hpVs }
    let gNu : dmFiniteTypeProperStacks.points a.source.X →
        dmFiniteTypeProperStacks.points W.W.toStack :=
      Quot.map (fun q => ⟨q.S, q.isSpecOfField, (a.nu.left.app ⟨Opposite.op q.S⟩).toFunctor.obj q.x⟩)
        (by
          rintro p q ⟨L, hL, i, j, ⟨e⟩⟩
          refine ⟨L, hL, i, j, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (a.nu.left.naturality i.op.toLoc)).symm.app p.x ≪≫
            (a.nu.left.app ⟨Opposite.op L⟩).toFunctor.mapIso e ≪≫
            (Cat.Hom.toNatIso (a.nu.left.naturality j.op.toLoc)).app q.x)
    have hgNu_field : ∀ q : StackFieldPoint a.source.X.toSchPseudofunctor,
        gNu (Quot.mk _ ⟨q.S, q.isSpecOfField, q.x⟩ :
          dmFiniteTypeProperStacks.points a.source.X) =
        (Quot.mk _ ⟨q.S, q.isSpecOfField,
          (a.nu.left.app ⟨Opposite.op q.S⟩).toFunctor.obj q.x⟩ :
          dmFiniteTypeProperStacks.points W.W.toStack) := fun _ => rfl
    have hgNu_scheme : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (s : T),
        gNu (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t s) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t a.nu.left) s := by
      intro T t s
      refine Quot.sound ⟨Spec (T.residueField s),
        ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
        (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (Opposite.op (Spec (T.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso (a.nu.left.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso
          (W.W.toStack.toSchPseudofunctor.mapId
            (.mk (Opposite.op (Spec (T.residueField s)))))).symm.app _
    let gJ : dmFiniteTypeProperStacks.points a.birationalOpen.X →
        dmFiniteTypeProperStacks.points W.W.toStack :=
      Quot.map (fun q => ⟨q.S, q.isSpecOfField,
          (a.birationalOpenMap.left.app ⟨Opposite.op q.S⟩).toFunctor.obj q.x⟩)
        (by
          rintro p q ⟨L, hL, i, j, ⟨e⟩⟩
          refine ⟨L, hL, i, j, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso
              (a.birationalOpenMap.left.naturality i.op.toLoc)).symm.app p.x ≪≫
            (a.birationalOpenMap.left.app ⟨Opposite.op L⟩).toFunctor.mapIso e ≪≫
            (Cat.Hom.toNatIso
              (a.birationalOpenMap.left.naturality j.op.toLoc)).app q.x)
    have hgJ_field : ∀ q : StackFieldPoint a.birationalOpen.X.toSchPseudofunctor,
        gJ (Quot.mk _ ⟨q.S, q.isSpecOfField, q.x⟩ :
          dmFiniteTypeProperStacks.points a.birationalOpen.X) =
        (Quot.mk _ ⟨q.S, q.isSpecOfField,
          (a.birationalOpenMap.left.app ⟨Opposite.op q.S⟩).toFunctor.obj q.x⟩ :
          dmFiniteTypeProperStacks.points W.W.toStack) := fun _ => rfl
    have hgJ_scheme : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) a.birationalOpen.X) (s : T),
        gJ (dmFiniteTypeProperStacks.pointOfScheme a.birationalOpen.X T t s) =
          dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
            (Pseudofunctor.StrongTrans.vcomp t a.birationalOpenMap.left) s := by
      intro T t s
      refine Quot.sound ⟨Spec (T.residueField s),
        ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
        (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (Opposite.op (Spec (T.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso
          (a.birationalOpenMap.left.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso
          (W.W.toStack.toSchPseudofunctor.mapId
            (.mk (Opposite.op (Spec (T.residueField s)))))).symm.app _
    have hSurjS : Function.Surjective
        (fun s : AS.U => dmFiniteTypeProperStacks.pointOfScheme a.source.X AS.U AS.map s) :=
      (points_atlas_and_space_agreement.2 AS).2.2
    have hSurjV : Function.Surjective
        (fun s : AV.U => dmFiniteTypeProperStacks.pointOfScheme a.birationalOpen.X AV.U AV.map s) :=
      (points_atlas_and_space_agreement.2 AV).2.2
    have hfPts_eq_gNu : fPts = gNu := by
      funext s
      obtain ⟨u, rfl⟩ := hSurjS s
      rw [hfPtsEq AS.U AS.map u, hgNu_scheme AS.U AS.map u]
    have hf_eq_gJ : f = gJ := by
      funext v
      obtain ⟨u, rfl⟩ := hSurjV v
      rw [hf_eq AV.U AV.map u, hgJ_scheme AV.U AV.map u]
    obtain ⟨⟨L, hL, xV⟩, rfl⟩ := Quot.exists_rep v
    have hEq := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      a.birationalProjectionEquivalence L
    letI : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.nu.left a.birationalOpenMap.left).app
      ⟨Opposite.op L⟩).toFunctor.IsEquivalence := hEq
    let qObj := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.nu.left a.birationalOpenMap.left).app
      ⟨Opposite.op L⟩).toFunctor.objPreimage xV
    let δ : qObj.snd ≅ xV :=
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.nu.left a.birationalOpenMap.left).app
        ⟨Opposite.op L⟩).toFunctor.objObjPreimageIso xV
    let iso0 : (a.nu.left.app ⟨Opposite.op L⟩).toFunctor.obj qObj.fst ≅
        (a.birationalOpenMap.left.app ⟨Opposite.op L⟩).toFunctor.obj xV :=
      qObj.iso ≪≫
        (a.birationalOpenMap.left.app ⟨Opposite.op L⟩).toFunctor.mapIso δ
    refine ⟨Quot.mk _ ⟨L, hL, qObj.fst⟩, ?_⟩
    rw [hfPts_eq_gNu, hf_eq_gJ]
    have h1 := hgNu_field { S := L, isSpecOfField := hL, x := qObj.fst }
    have h2 := hgJ_field { S := L, isSpecOfField := hL, x := xV }
    rw [h1, h2]
    exact Quot.sound ⟨L, hL, 𝟙 L, 𝟙 L,
      ⟨(W.W.toStack.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.mapIso iso0⟩⟩
  have hNe : ∃ s, fPts s ∈ A := by
    let f := Classical.choose (points_map_continuous (Y := W.W.toStack) a.birationalOpenMap.left)
    have hf_scheme := (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
      a.birationalOpenMap.left)).2
    have hf_dense := a.birationalDense
    have hANe : A.Nonempty :=
      @Dense.nonempty _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A
        W.irreducible.toNonempty hADense
    have hInter : ∃ w ∈ A, w ∈ Set.range f := by
      have h : @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
          (Set.range f) := hf_dense
      obtain ⟨w, hw⟩ :=
        ((@dense_iff_inter_open _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
          (Set.range f)).mp h A hAOpen hANe)
      exact ⟨w, hw.1, hw.2⟩
    obtain ⟨w, hwA, ⟨v, rfl⟩⟩ := hInter
    obtain ⟨s, hs⟩ := hLift f hf_scheme v
    exact ⟨s, by rw [hs]; exact hwA⟩
  have hOpen : @IsOpen (dmFiniteTypeProperStacks.points a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A) :=
    @Continuous.isOpen_preimage _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts hfPts _ hAOpen
  have hDense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (fPts ⁻¹' A) :=
    @IsOpen.dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A)
      hS_irred.toPreirreducibleSpace hOpen ⟨hNe.choose, hNe.choose_spec⟩
  exact hDense

end HodgeAtoms.Stack.IntegralSubstack
