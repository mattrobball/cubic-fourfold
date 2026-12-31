module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- A stable family in the fixed component gives the star with no
branches. Every input is an unoccupied slot of its centre. -/
theorem bigJFixed_star_centre {S : Scheme.{0}} {Y F : Over S} (i : F ⟶ Y)
    {B : Over S} {m : ℕ} (G : MarkedMapObject Y.hom B.hom (m+1))
    (P : MarkedMapObject F.hom B.hom (m+1)) (st : P.of.obj.IsStableMap)
    (u : pullback F.hom B.hom ⟶ pullback Y.hom B.hom)
    (hu : u ≫ pullback.snd _ _ = pullback.snd _ _)
    (hi : u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ i.left)
    (he : P.of.obj.postcomp u hu = G.of.obj) :
    ∃ d : BigJFixedStarFamily i (B := B) G,
      (∀ j (b : Fin (d.count j)) (x : B.left),
        d.right j ((d.arm j).of.obj.curve.marking b.castSucc x) ∉ Set.range d.left) ∧
      IsEmpty d.I ∧ ∀ a : Fin m,
      ∃ w : Fin d.slots, w ∉ Set.range d.slot ∧
        d.centre.of.obj.curve.marking w.castSucc ≫ d.left = G.of.obj.curve.marking a.castSucc := by
  obtain ⟨⟨g,hg⟩⟩ := G
  change P.of.obj.postcomp u hu = g at he
  subst g
  let G : MarkedMapObject Y.hom B.hom (m+1) := ⟨⟨P.of.obj.postcomp u hu,hg⟩⟩
  let d : BigJFixedStarFamily i (B := B) G :=
    { slots := m
      I := Empty
      finite := inferInstance
      slot := ⟨Empty.elim,fun {x} => x.elim⟩
      centre := P
      count := Empty.elim
      arm := fun j => j.elim
      stable := st
      stableArm := fun j => j.elim
      left := 𝟙 _
      right := fun j => j.elim
      closed := inferInstance
      closedArm := fun j => j.elim
      base := Category.id_comp _
      baseArm := fun j => j.elim
      map := by
        change 𝟙 _ ≫ (P.of.obj.map ≫ u) ≫ pullback.fst _ _ = _
        rw [Category.id_comp,Category.assoc,hi]
      mapArm := fun j => j.elim
      output := Category.comp_id _
      attach := fun j => j.elim
      inputs := by
        intro t
        constructor
        · rintro ⟨a,rfl⟩
          exact .inl ⟨a,by rintro ⟨j,_⟩; exact j.elim,Category.comp_id _⟩
        · rintro (⟨w,_,rfl⟩|⟨j,_⟩)
          · exact ⟨w,(Category.comp_id _).symm⟩
          · exact j.elim
      glue := by
        intro Z f _ _
        refine ⟨f,⟨Category.id_comp _,fun j => j.elim⟩,?_⟩
        exact fun t ht => (Category.id_comp t).symm.trans ht.1 }
  exact ⟨d,fun j => Empty.elim j,⟨fun j => Empty.elim j⟩,fun a => ⟨a,by rintro ⟨j,_⟩; exact Empty.elim j,Category.comp_id _⟩⟩
end HodgeAtoms
