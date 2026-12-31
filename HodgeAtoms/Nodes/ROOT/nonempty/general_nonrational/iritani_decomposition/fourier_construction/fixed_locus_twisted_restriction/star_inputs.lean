module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_ranges
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Every original input has a unique label on a free slot or on a
branch. The bijection identifies the actual sections over the base. -/
theorem bigJFixed_star_inputs {S : Scheme.{0}} {Y F : Over S} {i : F ⟶ Y}
    {B : Over S} [Nonempty B.left] {m : ℕ} {G : MarkedMapObject Y.hom B.hom (m+1)}
    (d : BigJFixedStarFamily i (B := B) G) :
    ∃ e : ({w : Fin d.slots // w ∉ Set.range d.slot} ⊕ (Σ j, Fin (d.count j))) ≃ Fin m,
      (∀ w, d.centre.of.obj.curve.marking w.val.castSucc ≫ d.left =
        G.of.obj.curve.marking (e (.inl w)).castSucc) ∧
      ∀ j a, (d.arm j).of.obj.curve.marking (Fin.castSucc a) ≫ d.right j =
        G.of.obj.curve.marking (e (.inr ⟨j,a⟩)).castSucc := by
  obtain ⟨_,dis,_,r,hl,hr⟩ := bigJFixed_star_ranges d
  obtain ⟨x⟩ := (inferInstance : Nonempty B.left)
  have inj {n} (C : PointedPrestableFamily B.left (n+1)) {j k : Fin n}
      (h : C.marking j.castSucc = C.marking k.castSucc) : j = k := by
    by_contra ne
    exact Set.disjoint_left.mp (C.pairwise_disjoint_range (fun he => ne (Fin.castSucc_injective _ he)))
      ⟨x,rfl⟩ ⟨x,by rw [h]⟩
  let U := {w : Fin d.slots // w ∉ Set.range d.slot}
  let J := Σ j, Fin (d.count j)
  let f : U ⊕ J → (B.left ⟶ G.of.obj.curve.total) :=
    Sum.elim (fun w => d.centre.of.obj.curve.marking w.val.castSucc ≫ d.left)
      (fun z => (d.arm z.1).of.obj.curve.marking z.2.castSucc ≫ d.right z.1)
  have cross (w : U) (z : J) (h : f (.inl w) = f (.inr z)) : False := by
    have he := congrArg (· ≫ r) h
    change (_ ≫ d.left) ≫ r = (_ ≫ d.right z.1) ≫ r at he
    rw [Category.assoc,hl,Category.comp_id,Category.assoc,hr,
      ← Category.assoc,(d.arm z.1).of.obj.curve.marking_comp_toBase,Category.id_comp] at he
    exact w.property ⟨z.1,(inj _ he).symm⟩
  have hf : Function.Injective f := by
    have := d.closed
    have := d.closedArm
    rintro (w|⟨j,a⟩) (u|⟨k,b⟩) h
    · exact congrArg Sum.inl (Subtype.ext (inj _ ((cancel_mono d.left).mp h)))
    · exact (cross _ _ h).elim
    · exact (cross _ _ h.symm).elim
    · have jk : j = k := by
        by_contra ne
        exact Set.disjoint_left.mp (dis j k ne)
          ⟨(d.arm j).of.obj.curve.marking a.castSucc x,rfl⟩
          ⟨_,congrArg (fun t : B.left ⟶ G.of.obj.curve.total => t x) h.symm⟩
      subst k
      have ab : a = b := inj _ ((cancel_mono (d.right j)).mp h)
      rw [ab]
  have pick (t : U ⊕ J) : ∃ b : Fin m, G.of.obj.curve.marking b.castSucc = f t := by
    apply (d.inputs _).mpr
    rcases t with w|⟨j,a⟩
    · exact .inl ⟨_,w.property,rfl⟩
    · exact .inr ⟨j,a,rfl⟩
  choose e he using pick
  have bij : Function.Bijective e := by
    constructor
    · intro a b h
      apply hf
      rw [← he,← he,h]
    · intro b
      obtain ⟨w,hw,eq⟩|⟨j,a,eq⟩ := (d.inputs _).mp ⟨b,rfl⟩
      · exact ⟨.inl ⟨w,hw⟩,inj _ ((he _).trans eq)⟩
      · exact ⟨.inr ⟨j,a⟩,inj _ ((he _).trans eq)⟩
  exact ⟨Equiv.ofBijective e bij,fun w => (he (.inl w)).symm,fun j a => (he (.inr ⟨j,a⟩)).symm⟩
end HodgeAtoms
