module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

/-- Component form of the associativity coherence, solved for the left whiskering of
the composition comparison: the component of `modulePullbackCompIso g h` whiskered
by the pullback along `f` is the inverse composition comparison along `f` and
`g.comp h`, then the inverse associator comparison, then the composition comparison
along `f.comp g` and `h`, then the pullback along `h` of the composition comparison
along `f` and `g`. -/
theorem modulePullbackCompWhiskerLeft_app
    {C D B E : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B] [Category.{w} E]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {H : GrothendieckTopology B} [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {I : GrothendieckTopology E} [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) (h : RingedToposMorphism T U)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Functor.isoWhiskerLeft (modulePullback R S f) (modulePullbackCompIso g h)).hom.app M =
      (modulePullbackCompIso f (RingedToposMorphism.comp g h)).inv.app M ≫
        (modulePullbackTwoIso (RingedToposMorphism.associator f g h)).inv.app M ≫
        (modulePullbackCompIso (RingedToposMorphism.comp f g) h).hom.app M ≫
        (modulePullback T U h).map ((modulePullbackCompIso f g).hom.app M) := by
  have hh := congrArg (fun i => i.hom.app M)
    (modulePullback_coherence.2.2.1 f g h)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id] at hh
  apply (cancel_epi
    ((modulePullbackCompIso f (RingedToposMorphism.comp g h)).hom.app M)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp]
  apply (cancel_epi
    ((modulePullbackTwoIso (RingedToposMorphism.associator f g h)).hom.app M)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp]
  exact hh

/-- Component form of the associativity coherence, solved for the right whiskering of
the composition comparison: the component of `modulePullbackCompIso f g` whiskered
by the pullback along `h` is the inverse composition comparison along `f.comp g`
and `h`, then the associator comparison, then the composition comparison along `f`
and `g.comp h`, then the left whiskering of the composition comparison along `g`
and `h` by the pullback along `f`. -/
theorem modulePullbackCompWhiskerRight_app
    {C D B E : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B] [Category.{w} E]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {H : GrothendieckTopology B} [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {I : GrothendieckTopology E} [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) (h : RingedToposMorphism T U)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Functor.isoWhiskerRight (modulePullbackCompIso f g) (modulePullback T U h)).hom.app M =
      (modulePullbackCompIso (RingedToposMorphism.comp f g) h).inv.app M ≫
        (modulePullbackTwoIso (RingedToposMorphism.associator f g h)).hom.app M ≫
        (modulePullbackCompIso f (RingedToposMorphism.comp g h)).hom.app M ≫
        (Functor.isoWhiskerLeft (modulePullback R S f)
          (modulePullbackCompIso g h)).hom.app M := by
  have hh := congrArg (fun i => i.hom.app M)
    (modulePullback_coherence.2.2.1 f g h)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id] at hh
  apply (cancel_epi
    ((modulePullbackCompIso (RingedToposMorphism.comp f g) h).hom.app M)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp]
  exact hh.symm

/-- Component form of the naturality of the composition comparison in the second
factor, solved for the left whiskering of the two-morphism comparison: given a
ring-compatible whiskering `c` of `b` by `f` satisfying the composition square, the
component of the left whiskering of `modulePullbackTwoIso b` by the pullback along
`f` is the inverse composition comparison along `f` and `g`, then the comparison of
`c`, then the composition comparison along `f` and `g'`. -/
theorem modulePullbackTwoWhiskerLeft_app
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {H : GrothendieckTopology B} [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g g' : RingedToposMorphism S T)
    (b : RingedToposMorphism.Iso g g')
    (c : RingedToposMorphism.Iso (RingedToposMorphism.comp f g)
      (RingedToposMorphism.comp f g'))
    (hc : modulePullbackTwoIso c ≪≫ modulePullbackCompIso f g' =
      modulePullbackCompIso f g ≪≫
        Functor.isoWhiskerLeft (modulePullback R S f) (modulePullbackTwoIso b))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Functor.isoWhiskerLeft (modulePullback R S f)
      (modulePullbackTwoIso b)).hom.app M =
    (modulePullbackCompIso f g).inv.app M ≫ (modulePullbackTwoIso c).hom.app M ≫
      (modulePullbackCompIso f g').hom.app M := by
  have h := congrArg (fun i => i.hom.app M) hc
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] at h
  apply (cancel_epi ((modulePullbackCompIso f g).hom.app M)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp]
  exact h.symm

/-- Component form of the naturality of the composition comparison in the first
factor, solved for the right whiskering of the two-morphism comparison: given a
ring-compatible whiskering `c` of `b` by `g` satisfying the composition square, the
component of the right whiskering of `modulePullbackTwoIso b` by the pullback along
`g` is the inverse composition comparison along `f` and `g`, then the comparison of
`c`, then the composition comparison along `f'` and `g`. -/
theorem modulePullbackTwoWhiskerRight_app
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {H : GrothendieckTopology B} [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f f' : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (b : RingedToposMorphism.Iso f f')
    (c : RingedToposMorphism.Iso (RingedToposMorphism.comp f g)
      (RingedToposMorphism.comp f' g))
    (hc : modulePullbackTwoIso c ≪≫ modulePullbackCompIso f' g =
      modulePullbackCompIso f g ≪≫
        Functor.isoWhiskerRight (modulePullbackTwoIso b) (modulePullback S T g))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Functor.isoWhiskerRight (modulePullbackTwoIso b)
      (modulePullback S T g)).hom.app M =
    (modulePullbackCompIso f g).inv.app M ≫ (modulePullbackTwoIso c).hom.app M ≫
      (modulePullbackCompIso f' g).hom.app M := by
  have h := congrArg (fun i => i.hom.app M) hc
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app] at h
  apply (cancel_epi ((modulePullbackCompIso f g).hom.app M)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp]
  exact h.symm

/-- Component form of the composition square for a whiskering in the second factor:
the composition comparison along `f` and `g`, followed by the left whiskering of
the two-morphism comparison of `b`, is the comparison of the whiskering `c`,
followed by the composition comparison along `f` and `g'`. -/
theorem modulePullbackCompTwoWhiskerLeft_app
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {H : GrothendieckTopology B} [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g g' : RingedToposMorphism S T)
    (b : RingedToposMorphism.Iso g g')
    (c : RingedToposMorphism.Iso (RingedToposMorphism.comp f g)
      (RingedToposMorphism.comp f g'))
    (hc : modulePullbackTwoIso c ≪≫ modulePullbackCompIso f g' =
      modulePullbackCompIso f g ≪≫
        Functor.isoWhiskerLeft (modulePullback R S f) (modulePullbackTwoIso b))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (modulePullbackCompIso f g).hom.app M ≫
      (Functor.isoWhiskerLeft (modulePullback R S f)
        (modulePullbackTwoIso b)).hom.app M =
    (modulePullbackTwoIso c).hom.app M ≫ (modulePullbackCompIso f g').hom.app M := by
  have h := congrArg (fun i => i.hom.app M) hc
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] at h
  exact h.symm

/-- The two-morphism comparison of the identity ringed 2-morphism is the identity
comparison. -/
theorem modulePullbackTwoIso_refl_apply
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) :
    modulePullbackTwoIso (RingedToposMorphism.Iso.refl f) = Iso.refl _ :=
  modulePullback_coherence.1 f

/-- Component form of the associativity coherence, solved for the left whiskering of
the composition comparison, inverse form: the inverse component of
`modulePullbackCompIso g h` whiskered by the pullback along `f` is the pullback
along `h` of the inverse composition comparison along `f` and `g`, then the inverse
composition comparison along `f.comp g` and `h`, then the associator comparison,
then the composition comparison along `f` and `g.comp h`. -/
theorem modulePullbackCompWhiskerLeft_inv_app
    {C D B E : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B] [Category.{w} E]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {H : GrothendieckTopology B} [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {I : GrothendieckTopology E} [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) (h : RingedToposMorphism T U)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Functor.isoWhiskerLeft (modulePullback R S f) (modulePullbackCompIso g h)).inv.app M =
      (modulePullback T U h).map ((modulePullbackCompIso f g).inv.app M) ≫
        (modulePullbackCompIso (RingedToposMorphism.comp f g) h).inv.app M ≫
        (modulePullbackTwoIso (RingedToposMorphism.associator f g h)).hom.app M ≫
        (modulePullbackCompIso f (RingedToposMorphism.comp g h)).hom.app M := by
  have hh := modulePullbackCompWhiskerLeft_app f g h M
  apply (cancel_mono
    ((Functor.isoWhiskerLeft (modulePullback R S f)
      (modulePullbackCompIso g h)).hom.app M)).mp
  rw [Iso.inv_hom_id_app, hh]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id, Category.comp_id, Category.id_comp,
    Functor.comp_obj]


/-- Component form of the two-morphism comparison of a vertical composite: the
component of `modulePullbackTwoIso (a.trans b)` is the composite of the
components of `modulePullbackTwoIso a` and `modulePullbackTwoIso b`. -/
theorem modulePullbackTwoIso_trans_app
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f g h : RingedToposMorphism R S}
    (a : RingedToposMorphism.Iso f g) (b : RingedToposMorphism.Iso g h)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (modulePullbackTwoIso (RingedToposMorphism.Iso.trans a b)).hom.app M =
      (modulePullbackTwoIso a).hom.app M ≫ (modulePullbackTwoIso b).hom.app M := by
  have hh := congrArg (fun i => i.hom.app M) (modulePullback_coherence.2.1 a b)
  simpa only [Iso.trans_hom, NatTrans.comp_app] using hh


/-- The two-morphism comparison of a vertical composite is the composite of the
two-morphism comparisons. -/
theorem modulePullbackTwoIso_trans
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f g h : RingedToposMorphism R S}
    (a : RingedToposMorphism.Iso f g) (b : RingedToposMorphism.Iso g h) :
    modulePullbackTwoIso (RingedToposMorphism.Iso.trans a b) =
      modulePullbackTwoIso a ≪≫ modulePullbackTwoIso b := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  simp only [Iso.trans_hom, NatTrans.comp_app]
  exact modulePullbackTwoIso_trans_app a b M

end CategoryTheory.Sheaf
